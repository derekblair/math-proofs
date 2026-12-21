import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 20 to 39 of the count triple (8, 16, 36) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 20. A private group that is empty is not listed. -/
def base0_0020 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 4}, {2, 4}, {2, 5}, {3, 5}],
   [8, 3, 3, 3, 3, 2, 2, 2, 1, 1, 2, 1, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0020_nz : NeZero base0_0020.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0020_U : List (Fin base0_0020.n × Fin base0_0020.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (12 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (10 : Fin 13))]

theorem base0_0020_unknowns : base0_0020.unknownList = base0_0020_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0020_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 5), 1), (.pos (.paircap 4 6), 2),
    (.pos (.paircap 4 11), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3), (.pos (.impossibleFloor {3, 5} [0, 4, 6, 12]), 3),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 8, 9]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8, 10]), 1),
    (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 12]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9, 10]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 12]), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.pair 2 4 (none : Option (Fin 13))), 1), (.pos (.sees 0 4 [5, 8, 9, 10]), 1), (.pos (.sees 0 5 [6, 11, 12]), 1),
    (.pos (.sees 2 5 [6, 11, 12]), 1), (.pos (.sees 5 5 [6, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0020_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [143], [935], [1323], [4179], [1581], [6233], [], [], [], [], [1824], [6208], [6208], [6208]]

/-- The masks are those of the entries. -/
theorem base0_0020_leafM_ok : base0_0020_leafM = base0_0020_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0020_plainE : base0_0020.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0020_inj : Function.Injective base0_0020.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0020_ok : Leaf.okPart base0_0020 [] base0_0020_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0020_chunk0 : Leaf.unkPartM base0_0020_leaf base0_0020_leafM (List.take 32 base0_0020_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0020_chunk1 : Leaf.unkPartM base0_0020_leaf base0_0020_leafM (List.take 32 (List.drop 32 base0_0020_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0020_chunk2 : Leaf.unkPartM base0_0020_leaf base0_0020_leafM (List.take 32 (List.drop 64 base0_0020_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0020_chunk3 : Leaf.unkPartM base0_0020_leaf base0_0020_leafM (List.take 32 (List.drop 96 base0_0020_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0020_rest : Leaf.restPart base0_0020 base0_0020_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0020_checked : Leaf.check base0_0020 [] base0_0020_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0020) (ok := base0_0020_leaf) (chunks := [(List.take 32 base0_0020_U), (List.take 32 (List.drop 32 base0_0020_U)), (List.take 32 (List.drop 64 base0_0020_U)), (List.take 32 (List.drop 96 base0_0020_U))]) base0_0020_ok rfl ?_ base0_0020_leafM_ok ?_ base0_0020_rest
  · rw [base0_0020_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0020_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0020_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0020_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0020_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 21. A private group that is empty is not listed. -/
def base0_0021 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 4}, {2, 4}, {2, 5}, {3, 4}, {3, 5}],
   [8, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 2, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0021_nz : NeZero base0_0021.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0021_U : List (Fin base0_0021.n × Fin base0_0021.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base0_0021_unknowns : base0_0021.unknownList = base0_0021_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0021_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 6), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2),
    (.pos (.floor {2, 5} [0, 3, 6, 11]), 2), (.pos (.floor {3, 5} [0, 4, 6, 13]), 2), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 2), (.pos (.nosilent 0 7 1 2), 2), (.pos (.pair 1 6 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 4 [5, 8, 9, 10, 12]), 2), (.pos (.sees 6 0 [1, 7, 8]), 1), (.pos (.sees 6 1 [2, 7, 9]), 1),
    (.pos (.sees 6 4 [5, 8, 9, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0021_leafM : List (List ℕ) :=
  [[], [], [], [2121], [8273], [], [], [], [], [5920], [386], [644], [5920]]

/-- The masks are those of the entries. -/
theorem base0_0021_leafM_ok : base0_0021_leafM = base0_0021_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0021_plainE : base0_0021.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0021_inj : Function.Injective base0_0021.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0021_ok : Leaf.okPart base0_0021 [] base0_0021_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0021_chunk0 : Leaf.unkPartM base0_0021_leaf base0_0021_leafM (List.take 32 base0_0021_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0021_chunk1 : Leaf.unkPartM base0_0021_leaf base0_0021_leafM (List.take 32 (List.drop 32 base0_0021_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0021_chunk2 : Leaf.unkPartM base0_0021_leaf base0_0021_leafM (List.take 32 (List.drop 64 base0_0021_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0021_chunk3 : Leaf.unkPartM base0_0021_leaf base0_0021_leafM (List.take 32 (List.drop 96 base0_0021_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0021_chunk4 : Leaf.unkPartM base0_0021_leaf base0_0021_leafM (List.take 32 (List.drop 128 base0_0021_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0021_rest : Leaf.restPart base0_0021 base0_0021_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0021_checked : Leaf.check base0_0021 [] base0_0021_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0021) (ok := base0_0021_leaf) (chunks := [(List.take 32 base0_0021_U), (List.take 32 (List.drop 32 base0_0021_U)), (List.take 32 (List.drop 64 base0_0021_U)), (List.take 32 (List.drop 96 base0_0021_U)), (List.take 32 (List.drop 128 base0_0021_U))]) base0_0021_ok rfl ?_ base0_0021_leafM_ok ?_ base0_0021_rest
  · rw [base0_0021_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0021_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0021_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0021_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0021_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0021_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 22. A private group that is empty is not listed. -/
def base0_0022 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 5}, {2, 3}, {2, 4}, {3, 5}, {4, 5}],
   [8, 3, 3, 3, 3, 2, 2, 2, 1, 1, 2, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0022_nz : NeZero base0_0022.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0022_U : List (Fin base0_0022.n × Fin base0_0022.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base0_0022_unknowns : base0_0022.unknownList = base0_0022_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0022_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 2), (.pos (.cap 3), 2),
    (.pos (.cap 6), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3), (.pos (.impossibleFloor {2, 3} [0, 3, 4, 10]), 3),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 9]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 10]), 1),
    (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8, 11]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 12]), 1), (.pos (.floor {0, 2, 4, 5} [0, 1, 3, 5, 6, 8, 11, 13]), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 10 3 4), 1), (.pos (.sees 0 4 [5, 8, 11, 13]), 1), (.pos (.sees 0 5 [6, 9, 12, 13]), 1),
    (.pos (.sees 1 3 [4, 10, 12]), 1), (.pos (.sees 1 5 [6, 9, 12, 13]), 1), (.pos (.sees 3 1 [2, 7, 9]), 1),
    (.pos (.sees 3 5 [6, 9, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0022_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [143], [711], [1051], [2347], [5209], [10603], [], [], [], [], [10528], [12864], [5136], [12864], [644], [12864]]

/-- The masks are those of the entries. -/
theorem base0_0022_leafM_ok : base0_0022_leafM = base0_0022_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0022_plainE : base0_0022.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0022_inj : Function.Injective base0_0022.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0022_ok : Leaf.okPart base0_0022 [] base0_0022_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0022_chunk0 : Leaf.unkPartM base0_0022_leaf base0_0022_leafM (List.take 32 base0_0022_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0022_chunk1 : Leaf.unkPartM base0_0022_leaf base0_0022_leafM (List.take 32 (List.drop 32 base0_0022_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0022_chunk2 : Leaf.unkPartM base0_0022_leaf base0_0022_leafM (List.take 32 (List.drop 64 base0_0022_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0022_chunk3 : Leaf.unkPartM base0_0022_leaf base0_0022_leafM (List.take 32 (List.drop 96 base0_0022_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0022_chunk4 : Leaf.unkPartM base0_0022_leaf base0_0022_leafM (List.take 32 (List.drop 128 base0_0022_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0022_rest : Leaf.restPart base0_0022 base0_0022_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0022_checked : Leaf.check base0_0022 [] base0_0022_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0022) (ok := base0_0022_leaf) (chunks := [(List.take 32 base0_0022_U), (List.take 32 (List.drop 32 base0_0022_U)), (List.take 32 (List.drop 64 base0_0022_U)), (List.take 32 (List.drop 96 base0_0022_U)), (List.take 32 (List.drop 128 base0_0022_U))]) base0_0022_ok rfl ?_ base0_0022_leafM_ok ?_ base0_0022_rest
  · rw [base0_0022_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0022_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0022_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0022_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0022_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0022_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 23. A private group that is empty is not listed. -/
def base0_0023 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 5}, {2, 3}, {2, 4}, {3, 5}, {4, 5}],
   [8, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0023_nz : NeZero base0_0023.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0023_U : List (Fin base0_0023.n × Fin base0_0023.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base0_0023_unknowns : base0_0023.unknownList = base0_0023_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0023_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 2), (.pos (.cap 4), 2),
    (.pos (.cap 5), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 8]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 10]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 12]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 11]), 1), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 12, 13]), 1), (.pos (.sees 0 0 [1, 7, 8]), 1),
    (.pos (.sees 0 2 [3, 10, 11]), 1), (.pos (.sees 0 4 [5, 8, 11, 13]), 1), (.pos (.sees 0 5 [6, 9, 12, 13]), 1),
    (.pos (.sees 2 2 [3, 10, 11]), 1), (.pos (.sees 2 4 [5, 8, 11, 13]), 1), (.pos (.sees 4 0 [1, 7, 8]), 1),
    (.pos (.sees 4 4 [5, 8, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0023_leafM : List (List ℕ) :=
  [[], [], [], [], [], [151], [423], [1053], [4693], [3129], [12917], [386], [3080], [10528], [12864], [3080], [10528], [386], [10528]]

/-- The masks are those of the entries. -/
theorem base0_0023_leafM_ok : base0_0023_leafM = base0_0023_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0023_plainE : base0_0023.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0023_inj : Function.Injective base0_0023.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0023_ok : Leaf.okPart base0_0023 [] base0_0023_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0023_chunk0 : Leaf.unkPartM base0_0023_leaf base0_0023_leafM (List.take 32 base0_0023_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0023_chunk1 : Leaf.unkPartM base0_0023_leaf base0_0023_leafM (List.take 32 (List.drop 32 base0_0023_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0023_chunk2 : Leaf.unkPartM base0_0023_leaf base0_0023_leafM (List.take 32 (List.drop 64 base0_0023_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0023_chunk3 : Leaf.unkPartM base0_0023_leaf base0_0023_leafM (List.take 32 (List.drop 96 base0_0023_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0023_chunk4 : Leaf.unkPartM base0_0023_leaf base0_0023_leafM (List.take 32 (List.drop 128 base0_0023_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0023_rest : Leaf.restPart base0_0023 base0_0023_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0023_checked : Leaf.check base0_0023 [] base0_0023_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0023) (ok := base0_0023_leaf) (chunks := [(List.take 32 base0_0023_U), (List.take 32 (List.drop 32 base0_0023_U)), (List.take 32 (List.drop 64 base0_0023_U)), (List.take 32 (List.drop 96 base0_0023_U)), (List.take 32 (List.drop 128 base0_0023_U))]) base0_0023_ok rfl ?_ base0_0023_leafM_ok ?_ base0_0023_rest
  · rw [base0_0023_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0023_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0023_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0023_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0023_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0023_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 24. A private group that is empty is not listed. -/
def base0_0024 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 5}, {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0024_nz : NeZero base0_0024.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0024_U : List (Fin base0_0024.n × Fin base0_0024.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (9 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (10 : Fin 16)), ((2 : Fin 16), (11 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (7 : Fin 16)), ((3 : Fin 16), (8 : Fin 16)), ((3 : Fin 16), (9 : Fin 16)), ((3 : Fin 16), (13 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (8 : Fin 16)), ((4 : Fin 16), (9 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (12 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (9 : Fin 16)), ((5 : Fin 16), (10 : Fin 16)), ((5 : Fin 16), (12 : Fin 16)), ((5 : Fin 16), (14 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (11 : Fin 16)), ((6 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (3 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (10 : Fin 16)), ((7 : Fin 16), (11 : Fin 16)), ((7 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((7 : Fin 16), (15 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (3 : Fin 16)), ((8 : Fin 16), (4 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (9 : Fin 16)), ((8 : Fin 16), (10 : Fin 16)), ((8 : Fin 16), (12 : Fin 16)), ((8 : Fin 16), (14 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (1 : Fin 16)), ((9 : Fin 16), (3 : Fin 16)), ((9 : Fin 16), (4 : Fin 16)), ((9 : Fin 16), (5 : Fin 16)), ((9 : Fin 16), (8 : Fin 16)), ((9 : Fin 16), (10 : Fin 16)), ((9 : Fin 16), (11 : Fin 16)), ((9 : Fin 16), (13 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (2 : Fin 16)), ((10 : Fin 16), (5 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (7 : Fin 16)), ((10 : Fin 16), (8 : Fin 16)), ((10 : Fin 16), (9 : Fin 16)), ((10 : Fin 16), (15 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (2 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (6 : Fin 16)), ((11 : Fin 16), (7 : Fin 16)), ((11 : Fin 16), (9 : Fin 16)), ((11 : Fin 16), (14 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (4 : Fin 16)), ((12 : Fin 16), (5 : Fin 16)), ((12 : Fin 16), (7 : Fin 16)), ((12 : Fin 16), (8 : Fin 16)), ((12 : Fin 16), (13 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (3 : Fin 16)), ((13 : Fin 16), (6 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (9 : Fin 16)), ((13 : Fin 16), (12 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (5 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (8 : Fin 16)), ((14 : Fin 16), (11 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (7 : Fin 16)), ((15 : Fin 16), (10 : Fin 16))]

theorem base0_0024_unknowns : base0_0024.unknownList = base0_0024_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0024_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 12), (.pos (.cap 1), 5), (.pos (.cap 2), 5),
    (.pos (.cap 3), 3), (.pos (.cap 4), 3), (.pos (.cap 5), 3),
    (.pos (.cap 6), 3), (.pos (.cap 8), 1), (.pos (.cap 9), 1),
    (.pos (.paircap 8 10), 1), (.pos (.paircap 9 10), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 12),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 3), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 3), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 8]), 2),
    (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 9]), 2), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8, 11]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 8, 13]), 1),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9, 12]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 14]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 11, 13]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 12, 14]), 1), (.pos (.floor {0, 2, 3, 4} [0, 1, 3, 4, 5, 8, 10, 11, 13]), 2), (.pos (.floor {0, 2, 4, 5} [0, 1, 3, 5, 6, 8, 11, 12, 15]), 1),
    (.pos (.floor {0, 3, 4, 5} [0, 1, 4, 5, 6, 8, 13, 14, 15]), 1), (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 9, 10, 12, 14]), 2), (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 9, 11, 12, 15]), 1),
    (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 13, 14, 15]), 1), (.pos (.nosilent 0 10 3 4), 2), (.pos (.sees 0 0 [1, 7, 8]), 1),
    (.pos (.sees 0 1 [2, 7, 9]), 1), (.pos (.sees 0 2 [3, 10, 11, 12]), 2), (.pos (.sees 0 3 [4, 10, 13, 14]), 2),
    (.pos (.sees 0 4 [5, 8, 11, 13, 15]), 4), (.pos (.sees 0 5 [6, 9, 12, 14, 15]), 4), (.pos (.sees 1 2 [3, 10, 11, 12]), 1),
    (.pos (.sees 1 3 [4, 10, 13, 14]), 1), (.pos (.sees 1 5 [6, 9, 12, 14, 15]), 3), (.pos (.sees 2 2 [3, 10, 11, 12]), 1),
    (.pos (.sees 2 3 [4, 10, 13, 14]), 1), (.pos (.sees 2 4 [5, 8, 11, 13, 15]), 3), (.pos (.sees 5 1 [2, 7, 9]), 1),
    (.pos (.sees 5 5 [6, 9, 12, 14, 15]), 1), (.pos (.sees 6 0 [1, 7, 8]), 1), (.pos (.sees 6 4 [5, 8, 11, 13, 15]), 1),
    (.pos (.sees 8 1 [2, 7, 9]), 1), (.pos (.sees 9 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0024_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [143], [151], [423], [711], [2347], [8499], [4685], [16981], [11321], [21593], [11579], [39275], [57715], [22109], [39533], [57973], [], [386], [644], [7176], [25616], [43296], [53824], [7176], [25616], [53824], [7176], [25616], [43296], [644], [53824], [386], [43296], [644], [386]]

/-- The masks are those of the entries. -/
theorem base0_0024_leafM_ok : base0_0024_leafM = base0_0024_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0024_plainE : base0_0024.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0024_inj : Function.Injective base0_0024.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0024_ok : Leaf.okPart base0_0024 [] base0_0024_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0024_chunk0 : Leaf.unkPartM base0_0024_leaf base0_0024_leafM (List.take 32 base0_0024_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0024_chunk1 : Leaf.unkPartM base0_0024_leaf base0_0024_leafM (List.take 32 (List.drop 32 base0_0024_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0024_chunk2 : Leaf.unkPartM base0_0024_leaf base0_0024_leafM (List.take 32 (List.drop 64 base0_0024_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0024_chunk3 : Leaf.unkPartM base0_0024_leaf base0_0024_leafM (List.take 32 (List.drop 96 base0_0024_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0024_chunk4 : Leaf.unkPartM base0_0024_leaf base0_0024_leafM (List.take 32 (List.drop 128 base0_0024_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0024_chunk5 : Leaf.unkPartM base0_0024_leaf base0_0024_leafM (List.take 32 (List.drop 160 base0_0024_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0024_rest : Leaf.restPart base0_0024 base0_0024_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0024_checked : Leaf.check base0_0024 [] base0_0024_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0024) (ok := base0_0024_leaf) (chunks := [(List.take 32 base0_0024_U), (List.take 32 (List.drop 32 base0_0024_U)), (List.take 32 (List.drop 64 base0_0024_U)), (List.take 32 (List.drop 96 base0_0024_U)), (List.take 32 (List.drop 128 base0_0024_U)), (List.take 32 (List.drop 160 base0_0024_U))]) base0_0024_ok rfl ?_ base0_0024_leafM_ok ?_ base0_0024_rest
  · rw [base0_0024_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0024_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0024_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0024_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0024_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0024_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0024_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 25. A private group that is empty is not listed. -/
def base0_0025 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 5}, {2, 4}, {3, 5}],
   [8, 3, 3, 3, 3, 2, 2, 2, 1, 1, 3, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0025_nz : NeZero base0_0025.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0025_U : List (Fin base0_0025.n × Fin base0_0025.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (9 : Fin 12)), ((8 : Fin 12), (11 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (8 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (6 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((10 : Fin 12), (11 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (2 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (7 : Fin 12)), ((11 : Fin 12), (8 : Fin 12)), ((11 : Fin 12), (10 : Fin 12))]

theorem base0_0025_unknowns : base0_0025.unknownList = base0_0025_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0025_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 5), 1), (.pos (.cap 6), 1), (.pos (.paircap 3 5), 1),
    (.pos (.paircap 3 8), 1), (.pos (.paircap 4 6), 1), (.pos (.paircap 4 9), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3), (.pos (.impossibleFloor {2, 4} [0, 3, 5, 10]), 3), (.pos (.impossibleFloor {3, 5} [0, 4, 6, 11]), 3),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 8]), 1), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 9]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8, 10]), 1),
    (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 11]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11]), 1),
    (.pos (.contact 0 3), 1), (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.sees 0 4 [5, 8, 10]), 1), (.pos (.sees 0 5 [6, 9, 11]), 1), (.pos (.sees 5 5 [6, 9, 11]), 1),
    (.pos (.sees 6 4 [5, 8, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0025_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [423], [711], [1323], [2131], [1069], [2645], [], [], [], [1312], [2624], [2624], [1312]]

/-- The masks are those of the entries. -/
theorem base0_0025_leafM_ok : base0_0025_leafM = base0_0025_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0025_plainE : base0_0025.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0025_inj : Function.Injective base0_0025.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0025_ok : Leaf.okPart base0_0025 [] base0_0025_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0025_chunk0 : Leaf.unkPartM base0_0025_leaf base0_0025_leafM (List.take 32 base0_0025_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0025_chunk1 : Leaf.unkPartM base0_0025_leaf base0_0025_leafM (List.take 32 (List.drop 32 base0_0025_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0025_chunk2 : Leaf.unkPartM base0_0025_leaf base0_0025_leafM (List.take 32 (List.drop 64 base0_0025_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0025_chunk3 : Leaf.unkPartM base0_0025_leaf base0_0025_leafM (List.take 32 (List.drop 96 base0_0025_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0025_rest : Leaf.restPart base0_0025 base0_0025_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0025_checked : Leaf.check base0_0025 [] base0_0025_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0025) (ok := base0_0025_leaf) (chunks := [(List.take 32 base0_0025_U), (List.take 32 (List.drop 32 base0_0025_U)), (List.take 32 (List.drop 64 base0_0025_U)), (List.take 32 (List.drop 96 base0_0025_U))]) base0_0025_ok rfl ?_ base0_0025_leafM_ok ?_ base0_0025_rest
  · rw [base0_0025_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0025_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0025_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0025_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0025_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 26. A private group that is empty is not listed. -/
def base0_0026 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 5}, {2, 4}, {2, 5}, {3, 4}, {3, 5}],
   [8, 3, 3, 3, 3, 2, 2, 2, 1, 1, 2, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0026_nz : NeZero base0_0026.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0026_U : List (Fin base0_0026.n × Fin base0_0026.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base0_0026_unknowns : base0_0026.unknownList = base0_0026_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0026_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 4), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.floor {0, 2, 3, 4} [0, 1, 3, 4, 5, 8, 10, 12]), 1),
    (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 9, 11, 13]), 1), (.pos (.sees 0 4 [5, 8, 10, 12]), 1), (.pos (.sees 0 5 [6, 9, 11, 13]), 1),
    (.pos (.sees 1 5 [6, 9, 11, 13]), 1), (.pos (.sees 2 4 [5, 8, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0026_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [143], [151], [5435], [10845], [5408], [10816], [10816], [5408]]

/-- The masks are those of the entries. -/
theorem base0_0026_leafM_ok : base0_0026_leafM = base0_0026_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0026_plainE : base0_0026.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0026_inj : Function.Injective base0_0026.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0026_ok : Leaf.okPart base0_0026 [] base0_0026_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0026_chunk0 : Leaf.unkPartM base0_0026_leaf base0_0026_leafM (List.take 32 base0_0026_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0026_chunk1 : Leaf.unkPartM base0_0026_leaf base0_0026_leafM (List.take 32 (List.drop 32 base0_0026_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0026_chunk2 : Leaf.unkPartM base0_0026_leaf base0_0026_leafM (List.take 32 (List.drop 64 base0_0026_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0026_chunk3 : Leaf.unkPartM base0_0026_leaf base0_0026_leafM (List.take 32 (List.drop 96 base0_0026_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0026_chunk4 : Leaf.unkPartM base0_0026_leaf base0_0026_leafM (List.take 32 (List.drop 128 base0_0026_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0026_rest : Leaf.restPart base0_0026 base0_0026_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0026_checked : Leaf.check base0_0026 [] base0_0026_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0026) (ok := base0_0026_leaf) (chunks := [(List.take 32 base0_0026_U), (List.take 32 (List.drop 32 base0_0026_U)), (List.take 32 (List.drop 64 base0_0026_U)), (List.take 32 (List.drop 96 base0_0026_U)), (List.take 32 (List.drop 128 base0_0026_U))]) base0_0026_ok rfl ?_ base0_0026_leafM_ok ?_ base0_0026_rest
  · rw [base0_0026_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0026_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0026_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0026_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0026_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0026_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 27. A private group that is empty is not listed. -/
def base0_0027 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}, {4, 5}],
   [8, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 4], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0027_nz : NeZero base0_0027.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0027_U : List (Fin base0_0027.n × Fin base0_0027.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base0_0027_unknowns : base0_0027.unknownList = base0_0027_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0027_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 4), 1), (.pos (.paircap 5 6), 4),
    (.pos (.impossibleFloor {4, 5} [0, 5, 6, 13]), 4), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8, 10]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9, 11]), 1),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 8, 9, 12]), 1), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 13]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 10, 11, 12]), 1),
    (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 13]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 13]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13]), 1),
    (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12]), 4), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 2),
    (.pos (.nosilent 0 8 1 3), 2), (.pos (.nosilent 0 9 1 4), 2), (.pos (.nosilent 0 10 2 3), 2),
    (.pos (.nosilent 0 11 2 4), 2), (.pos (.nosilent 0 12 3 4), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0027_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [1423], [2711], [4891], [8291], [7197], [8293], [8297], [8305], [], [], [], [], [], [], [], [], [], [], []]

/-- The masks are those of the entries. -/
theorem base0_0027_leafM_ok : base0_0027_leafM = base0_0027_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0027_plainE : base0_0027.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0027_inj : Function.Injective base0_0027.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0027_ok : Leaf.okPart base0_0027 [] base0_0027_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0027_chunk0 : Leaf.unkPartM base0_0027_leaf base0_0027_leafM (List.take 32 base0_0027_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0027_chunk1 : Leaf.unkPartM base0_0027_leaf base0_0027_leafM (List.take 32 (List.drop 32 base0_0027_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0027_chunk2 : Leaf.unkPartM base0_0027_leaf base0_0027_leafM (List.take 32 (List.drop 64 base0_0027_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0027_chunk3 : Leaf.unkPartM base0_0027_leaf base0_0027_leafM (List.take 32 (List.drop 96 base0_0027_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0027_chunk4 : Leaf.unkPartM base0_0027_leaf base0_0027_leafM (List.take 32 (List.drop 128 base0_0027_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0027_rest : Leaf.restPart base0_0027 base0_0027_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0027_checked : Leaf.check base0_0027 [] base0_0027_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0027) (ok := base0_0027_leaf) (chunks := [(List.take 32 base0_0027_U), (List.take 32 (List.drop 32 base0_0027_U)), (List.take 32 (List.drop 64 base0_0027_U)), (List.take 32 (List.drop 96 base0_0027_U)), (List.take 32 (List.drop 128 base0_0027_U))]) base0_0027_ok rfl ?_ base0_0027_leafM_ok ?_ base0_0027_rest
  · rw [base0_0027_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0027_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0027_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0027_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0027_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0027_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 28. A private group that is empty is not listed. -/
def base0_0028 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}],
   [8, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0028_nz : NeZero base0_0028.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0028_U : List (Fin base0_0028.n × Fin base0_0028.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (14 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base0_0028_unknowns : base0_0028.unknownList = base0_0028_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0028_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.paircap 5 6), 1), (.pos (.paircap 6 12), 1), (.pos (.paircap 9 12), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8, 10]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9, 11]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 10, 11]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 14]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14]), 1), (.pos (.floor {0, 2, 3, 4} [0, 1, 3, 4, 5, 8, 9, 12]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 6), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1), (.pos (.nosilent 0 9 1 4), 1),
    (.pos (.pair 1 5 (none : Option (Fin 15))), 1), (.pos (.nosilent 0 10 2 3), 1), (.pos (.nosilent 0 11 2 4), 1),
    (.pos (.pair 2 5 (none : Option (Fin 15))), 1), (.pos (.sees 0 4 [5, 12, 14]), 1), (.pos (.sees 1 5 [6, 13, 14]), 1),
    (.pos (.sees 2 5 [6, 13, 14]), 1), (.pos (.sees 5 1 [2, 7, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0028_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [1423], [2711], [3101], [20585], [24689], [4923], [], [], [], [], [], [], [], [], [], [], [20512], [24640], [24640], [3204]]

/-- The masks are those of the entries. -/
theorem base0_0028_leafM_ok : base0_0028_leafM = base0_0028_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0028_plainE : base0_0028.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0028_inj : Function.Injective base0_0028.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0028_ok : Leaf.okPart base0_0028 [] base0_0028_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0028_chunk0 : Leaf.unkPartM base0_0028_leaf base0_0028_leafM (List.take 32 base0_0028_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0028_chunk1 : Leaf.unkPartM base0_0028_leaf base0_0028_leafM (List.take 32 (List.drop 32 base0_0028_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0028_chunk2 : Leaf.unkPartM base0_0028_leaf base0_0028_leafM (List.take 32 (List.drop 64 base0_0028_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0028_chunk3 : Leaf.unkPartM base0_0028_leaf base0_0028_leafM (List.take 32 (List.drop 96 base0_0028_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0028_chunk4 : Leaf.unkPartM base0_0028_leaf base0_0028_leafM (List.take 32 (List.drop 128 base0_0028_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0028_rest : Leaf.restPart base0_0028 base0_0028_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0028_checked : Leaf.check base0_0028 [] base0_0028_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0028) (ok := base0_0028_leaf) (chunks := [(List.take 32 base0_0028_U), (List.take 32 (List.drop 32 base0_0028_U)), (List.take 32 (List.drop 64 base0_0028_U)), (List.take 32 (List.drop 96 base0_0028_U)), (List.take 32 (List.drop 128 base0_0028_U))]) base0_0028_ok rfl ?_ base0_0028_leafM_ok ?_ base0_0028_rest
  · rw [base0_0028_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0028_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0028_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0028_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0028_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0028_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 29. A private group that is empty is not listed. -/
def base0_0029 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 4}, {2, 4}, {3, 5}, {4, 5}],
   [8, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0029_nz : NeZero base0_0029.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0029_U : List (Fin base0_0029.n × Fin base0_0029.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (14 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (10 : Fin 15))]

theorem base0_0029_unknowns : base0_0029.unknownList = base0_0029_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0029_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 5), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.cap 6), 1), (.pos (.paircap 4 6), 2), (.pos (.floor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 13]), 2), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8, 10]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 8, 9]), 1),
    (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 9, 13]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10, 11, 12]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 11, 14]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 12]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14]), 1), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 3),
    (.pos (.nosilent 0 8 1 3), 2), (.pos (.nosilent 0 9 1 4), 3), (.pos (.pair 1 6 (none : Option (Fin 15))), 1),
    (.pos (.nosilent 0 10 2 3), 2), (.pos (.pair 2 6 (none : Option (Fin 15))), 1), (.pos (.sees 0 2 [3, 8, 10, 12]), 1),
    (.pos (.sees 0 4 [5, 11, 12, 14]), 2), (.pos (.sees 0 5 [6, 13, 14]), 1), (.pos (.sees 1 4 [5, 11, 12, 14]), 1),
    (.pos (.sees 2 3 [4, 9, 13]), 1), (.pos (.sees 3 5 [6, 13, 14]), 1), (.pos (.sees 4 1 [2, 7, 10, 11]), 1),
    (.pos (.sees 5 0 [1, 7, 8, 9]), 1), (.pos (.sees 6 2 [3, 8, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0029_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [135], [8273], [1423], [795], [8787], [7213], [18533], [4153], [24689], [], [], [], [], [], [], [], [], [], [5384], [22560], [24640], [22560], [8720], [24640], [3204], [898], [5384]]

/-- The masks are those of the entries. -/
theorem base0_0029_leafM_ok : base0_0029_leafM = base0_0029_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0029_plainE : base0_0029.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0029_inj : Function.Injective base0_0029.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0029_ok : Leaf.okPart base0_0029 [] base0_0029_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0029_chunk0 : Leaf.unkPartM base0_0029_leaf base0_0029_leafM (List.take 32 base0_0029_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0029_chunk1 : Leaf.unkPartM base0_0029_leaf base0_0029_leafM (List.take 32 (List.drop 32 base0_0029_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0029_chunk2 : Leaf.unkPartM base0_0029_leaf base0_0029_leafM (List.take 32 (List.drop 64 base0_0029_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0029_chunk3 : Leaf.unkPartM base0_0029_leaf base0_0029_leafM (List.take 32 (List.drop 96 base0_0029_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0029_chunk4 : Leaf.unkPartM base0_0029_leaf base0_0029_leafM (List.take 32 (List.drop 128 base0_0029_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0029_rest : Leaf.restPart base0_0029 base0_0029_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0029_checked : Leaf.check base0_0029 [] base0_0029_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0029) (ok := base0_0029_leaf) (chunks := [(List.take 32 base0_0029_U), (List.take 32 (List.drop 32 base0_0029_U)), (List.take 32 (List.drop 64 base0_0029_U)), (List.take 32 (List.drop 96 base0_0029_U)), (List.take 32 (List.drop 128 base0_0029_U))]) base0_0029_ok rfl ?_ base0_0029_leafM_ok ?_ base0_0029_rest
  · rw [base0_0029_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0029_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0029_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0029_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0029_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0029_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 30. A private group that is empty is not listed. -/
def base0_0030 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0030_nz : NeZero base0_0030.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0030_U : List (Fin base0_0030.n × Fin base0_0030.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (9 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (7 : Fin 16)), ((3 : Fin 16), (9 : Fin 16)), ((3 : Fin 16), (11 : Fin 16)), ((3 : Fin 16), (13 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (8 : Fin 16)), ((4 : Fin 16), (10 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (12 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (8 : Fin 16)), ((5 : Fin 16), (9 : Fin 16)), ((5 : Fin 16), (10 : Fin 16)), ((5 : Fin 16), (12 : Fin 16)), ((5 : Fin 16), (14 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (11 : Fin 16)), ((6 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (3 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((7 : Fin 16), (15 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (4 : Fin 16)), ((8 : Fin 16), (5 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (11 : Fin 16)), ((8 : Fin 16), (13 : Fin 16)), ((8 : Fin 16), (14 : Fin 16)), ((8 : Fin 16), (15 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (2 : Fin 16)), ((9 : Fin 16), (3 : Fin 16)), ((9 : Fin 16), (5 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (10 : Fin 16)), ((9 : Fin 16), (11 : Fin 16)), ((9 : Fin 16), (12 : Fin 16)), ((9 : Fin 16), (15 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (4 : Fin 16)), ((10 : Fin 16), (5 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (9 : Fin 16)), ((10 : Fin 16), (13 : Fin 16)), ((10 : Fin 16), (14 : Fin 16)), ((10 : Fin 16), (15 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (3 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (6 : Fin 16)), ((11 : Fin 16), (8 : Fin 16)), ((11 : Fin 16), (9 : Fin 16)), ((11 : Fin 16), (12 : Fin 16)), ((11 : Fin 16), (14 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (4 : Fin 16)), ((12 : Fin 16), (5 : Fin 16)), ((12 : Fin 16), (7 : Fin 16)), ((12 : Fin 16), (9 : Fin 16)), ((12 : Fin 16), (11 : Fin 16)), ((12 : Fin 16), (13 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (3 : Fin 16)), ((13 : Fin 16), (6 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (8 : Fin 16)), ((13 : Fin 16), (10 : Fin 16)), ((13 : Fin 16), (12 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (5 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (8 : Fin 16)), ((14 : Fin 16), (10 : Fin 16)), ((14 : Fin 16), (11 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (7 : Fin 16)), ((15 : Fin 16), (8 : Fin 16)), ((15 : Fin 16), (9 : Fin 16)), ((15 : Fin 16), (10 : Fin 16))]

theorem base0_0030_unknowns : base0_0030.unknownList = base0_0030_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0030_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 17), (.pos (.cap 1), 5),
    (.pos (.cap 2), 6), (.pos (.cap 3), 6), (.pos (.cap 4), 5),
    (.pos (.cap 5), 5), (.pos (.cap 6), 5), (.pos (.cap 10), 1),
    (.pos (.cap 11), 1), (.pos (.cap 12), 1), (.pos (.cap 13), 1),
    (.pos (.cap 14), 1), (.pos (.cap 15), 1), (.pos (.paircap 7 13), 2),
    (.pos (.paircap 8 14), 3), (.pos (.paircap 9 11), 2), (.pos (.paircap 9 12), 3),
    (.pos (.paircap 10 13), 1), (.pos (.floor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {0, 2} [0, 1, 3, 8]), 1),
    (.pos (.floor {0, 3} [0, 1, 4, 9]), 1), (.pos (.floor {1, 4} [0, 2, 5, 11]), 2), (.pos (.floor {2, 5} [0, 3, 6, 12]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8, 10]), 5), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9]), 2), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 8, 9]), 1),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10, 11]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 10, 12]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 11, 15]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 15]), 2), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14, 15]), 3), (.pos (.floor {0, 1, 3, 4} [0, 1, 2, 4, 5, 7, 9, 11, 13]), 2),
    (.pos (.floor {0, 2, 3, 5} [0, 1, 3, 4, 6, 8, 9, 12, 14]), 3), (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 10, 11, 13]), 2), (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 10, 12, 14]), 1),
    (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 10, 11, 12, 15]), 1), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 11, 13, 14, 15]), 1), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 12, 13, 14, 15]), 1),
    (.pos (.contact 0 1), 5), (.pos (.contact 0 2), 2), (.pos (.contact 0 5), 1),
    (.pos (.contact 0 6), 2), (.pos (.nosilent 0 7 1 2), 6), (.pos (.nosilent 0 8 1 3), 4),
    (.pos (.nosilent 0 9 1 4), 3), (.pos (.pair 1 5 (none : Option (Fin 16))), 2), (.pos (.nosilent 0 10 2 3), 4),
    (.pos (.pair 2 4 (none : Option (Fin 16))), 1), (.pos (.pair 3 4 (none : Option (Fin 16))), 1), (.pos (.sees 0 2 [3, 8, 10, 12]), 2),
    (.pos (.sees 0 3 [4, 9, 13, 14]), 4), (.pos (.sees 0 4 [5, 11, 13, 15]), 4), (.pos (.sees 0 5 [6, 12, 14, 15]), 4),
    (.pos (.sees 1 4 [5, 11, 13, 15]), 3), (.pos (.sees 1 5 [6, 12, 14, 15]), 2), (.pos (.sees 2 3 [4, 9, 13, 14]), 1),
    (.pos (.sees 2 5 [6, 12, 14, 15]), 3), (.pos (.sees 3 3 [4, 9, 13, 14]), 1), (.pos (.sees 3 4 [5, 11, 13, 15]), 2),
    (.pos (.sees 5 0 [1, 7, 8, 9]), 2), (.pos (.sees 5 2 [3, 8, 10, 12]), 1), (.pos (.sees 6 0 [1, 7, 8, 9]), 1),
    (.pos (.sees 6 1 [2, 7, 10, 11]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0030_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [135], [267], [531], [2085], [4169], [1423], [663], [795], [3117], [5197], [34917], [36969], [57457], [10935], [21339], [11325], [21597], [40045], [59509], [61561], [], [], [], [], [], [], [], [], [], [], [], [5384], [25104], [43040], [53312], [43040], [53312], [25104], [53312], [25104], [43040], [898], [5384], [898], [3204]]

/-- The masks are those of the entries. -/
theorem base0_0030_leafM_ok : base0_0030_leafM = base0_0030_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0030_plainE : base0_0030.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0030_inj : Function.Injective base0_0030.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0030_ok : Leaf.okPart base0_0030 [] base0_0030_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0030_chunk0 : Leaf.unkPartM base0_0030_leaf base0_0030_leafM (List.take 32 base0_0030_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0030_chunk1 : Leaf.unkPartM base0_0030_leaf base0_0030_leafM (List.take 32 (List.drop 32 base0_0030_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0030_chunk2 : Leaf.unkPartM base0_0030_leaf base0_0030_leafM (List.take 32 (List.drop 64 base0_0030_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0030_chunk3 : Leaf.unkPartM base0_0030_leaf base0_0030_leafM (List.take 32 (List.drop 96 base0_0030_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0030_chunk4 : Leaf.unkPartM base0_0030_leaf base0_0030_leafM (List.take 32 (List.drop 128 base0_0030_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0030_chunk5 : Leaf.unkPartM base0_0030_leaf base0_0030_leafM (List.take 32 (List.drop 160 base0_0030_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0030_rest : Leaf.restPart base0_0030 base0_0030_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0030_checked : Leaf.check base0_0030 [] base0_0030_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0030) (ok := base0_0030_leaf) (chunks := [(List.take 32 base0_0030_U), (List.take 32 (List.drop 32 base0_0030_U)), (List.take 32 (List.drop 64 base0_0030_U)), (List.take 32 (List.drop 96 base0_0030_U)), (List.take 32 (List.drop 128 base0_0030_U)), (List.take 32 (List.drop 160 base0_0030_U))]) base0_0030_ok rfl ?_ base0_0030_leafM_ok ?_ base0_0030_rest
  · rw [base0_0030_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0030_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0030_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0030_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0030_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0030_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0030_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 31. A private group that is empty is not listed. -/
def base0_0031 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {0, 3}, {1, 4}, {2, 4}, {2, 5}, {3, 5}, {4, 5}],
   [8, 3, 3, 3, 3, 2, 2, 1, 1, 1, 2, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0031_nz : NeZero base0_0031.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0031_U : List (Fin base0_0031.n × Fin base0_0031.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base0_0031_unknowns : base0_0031.unknownList = base0_0031_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0031_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 2), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.cap 6), 1), (.pos (.cap 14), 1), (.pos (.paircap 8 14), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 10]), 1),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 8, 9]), 1), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 9, 13]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10, 11]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 12, 13]), 1), (.pos (.floor {0, 2, 4, 5} [0, 1, 3, 5, 6, 8, 11, 12, 14]), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1),
    (.pos (.nosilent 0 9 1 4), 1), (.pos (.pair 2 4 (none : Option (Fin 15))), 1), (.pos (.pair 5 6 (some 14 : Option (Fin 15))), 1),
    (.pos (.sees 0 4 [5, 10, 11, 14]), 2), (.pos (.sees 0 5 [6, 12, 13, 14]), 2), (.pos (.sees 1 4 [5, 10, 11, 14]), 1),
    (.pos (.sees 1 5 [6, 12, 13, 14]), 1), (.pos (.sees 2 5 [6, 12, 13, 14]), 1), (.pos (.sees 4 4 [5, 10, 11, 14]), 1),
    (.pos (.sees 5 3 [4, 9, 13]), 1), (.pos (.sees 6 1 [2, 7, 10]), 1), (.pos (.sees 14 1 [2, 7, 10]), 1),
    (.pos (.sees 14 2 [3, 8, 11, 12]), 1), (.pos (.sees 14 3 [4, 9, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0031_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [399], [663], [1191], [795], [8787], [3117], [12377], [22891], [], [], [], [], [], [], [], [19488], [28736], [19488], [28736], [28736], [19488], [8720], [1156], [1156], [6408], [8720]]

/-- The masks are those of the entries. -/
theorem base0_0031_leafM_ok : base0_0031_leafM = base0_0031_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0031_plainE : base0_0031.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0031_inj : Function.Injective base0_0031.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0031_ok : Leaf.okPart base0_0031 [] base0_0031_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0031_chunk0 : Leaf.unkPartM base0_0031_leaf base0_0031_leafM (List.take 32 base0_0031_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0031_chunk1 : Leaf.unkPartM base0_0031_leaf base0_0031_leafM (List.take 32 (List.drop 32 base0_0031_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0031_chunk2 : Leaf.unkPartM base0_0031_leaf base0_0031_leafM (List.take 32 (List.drop 64 base0_0031_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0031_chunk3 : Leaf.unkPartM base0_0031_leaf base0_0031_leafM (List.take 32 (List.drop 96 base0_0031_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0031_chunk4 : Leaf.unkPartM base0_0031_leaf base0_0031_leafM (List.take 32 (List.drop 128 base0_0031_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0031_rest : Leaf.restPart base0_0031 base0_0031_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0031_checked : Leaf.check base0_0031 [] base0_0031_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0031) (ok := base0_0031_leaf) (chunks := [(List.take 32 base0_0031_U), (List.take 32 (List.drop 32 base0_0031_U)), (List.take 32 (List.drop 64 base0_0031_U)), (List.take 32 (List.drop 96 base0_0031_U)), (List.take 32 (List.drop 128 base0_0031_U))]) base0_0031_ok rfl ?_ base0_0031_leafM_ok ?_ base0_0031_rest
  · rw [base0_0031_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0031_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0031_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0031_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0031_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0031_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 32. A private group that is empty is not listed. -/
def base0_0032 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {0, 3}, {1, 4}, {1, 5}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0032_nz : NeZero base0_0032.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0032_U : List (Fin base0_0032.n × Fin base0_0032.n) :=
  [((0 : Fin 17), (0 : Fin 17)), ((0 : Fin 17), (1 : Fin 17)), ((0 : Fin 17), (2 : Fin 17)), ((0 : Fin 17), (3 : Fin 17)), ((0 : Fin 17), (4 : Fin 17)), ((0 : Fin 17), (5 : Fin 17)), ((0 : Fin 17), (6 : Fin 17)), ((0 : Fin 17), (7 : Fin 17)), ((0 : Fin 17), (8 : Fin 17)), ((0 : Fin 17), (9 : Fin 17)), ((0 : Fin 17), (10 : Fin 17)), ((0 : Fin 17), (11 : Fin 17)), ((0 : Fin 17), (12 : Fin 17)), ((0 : Fin 17), (13 : Fin 17)), ((0 : Fin 17), (14 : Fin 17)), ((0 : Fin 17), (15 : Fin 17)), ((0 : Fin 17), (16 : Fin 17)), ((1 : Fin 17), (0 : Fin 17)), ((1 : Fin 17), (2 : Fin 17)), ((1 : Fin 17), (3 : Fin 17)), ((1 : Fin 17), (4 : Fin 17)), ((1 : Fin 17), (5 : Fin 17)), ((1 : Fin 17), (6 : Fin 17)), ((1 : Fin 17), (10 : Fin 17)), ((1 : Fin 17), (11 : Fin 17)), ((1 : Fin 17), (12 : Fin 17)), ((1 : Fin 17), (13 : Fin 17)), ((1 : Fin 17), (14 : Fin 17)), ((1 : Fin 17), (15 : Fin 17)), ((1 : Fin 17), (16 : Fin 17)), ((2 : Fin 17), (0 : Fin 17)), ((2 : Fin 17), (1 : Fin 17)), ((2 : Fin 17), (3 : Fin 17)), ((2 : Fin 17), (4 : Fin 17)), ((2 : Fin 17), (5 : Fin 17)), ((2 : Fin 17), (6 : Fin 17)), ((2 : Fin 17), (8 : Fin 17)), ((2 : Fin 17), (9 : Fin 17)), ((2 : Fin 17), (12 : Fin 17)), ((2 : Fin 17), (13 : Fin 17)), ((2 : Fin 17), (14 : Fin 17)), ((2 : Fin 17), (15 : Fin 17)), ((2 : Fin 17), (16 : Fin 17)), ((3 : Fin 17), (0 : Fin 17)), ((3 : Fin 17), (1 : Fin 17)), ((3 : Fin 17), (2 : Fin 17)), ((3 : Fin 17), (4 : Fin 17)), ((3 : Fin 17), (5 : Fin 17)), ((3 : Fin 17), (6 : Fin 17)), ((3 : Fin 17), (7 : Fin 17)), ((3 : Fin 17), (9 : Fin 17)), ((3 : Fin 17), (10 : Fin 17)), ((3 : Fin 17), (11 : Fin 17)), ((3 : Fin 17), (14 : Fin 17)), ((3 : Fin 17), (15 : Fin 17)), ((3 : Fin 17), (16 : Fin 17)), ((4 : Fin 17), (0 : Fin 17)), ((4 : Fin 17), (1 : Fin 17)), ((4 : Fin 17), (2 : Fin 17)), ((4 : Fin 17), (3 : Fin 17)), ((4 : Fin 17), (5 : Fin 17)), ((4 : Fin 17), (6 : Fin 17)), ((4 : Fin 17), (7 : Fin 17)), ((4 : Fin 17), (8 : Fin 17)), ((4 : Fin 17), (10 : Fin 17)), ((4 : Fin 17), (11 : Fin 17)), ((4 : Fin 17), (12 : Fin 17)), ((4 : Fin 17), (13 : Fin 17)), ((4 : Fin 17), (16 : Fin 17)), ((5 : Fin 17), (0 : Fin 17)), ((5 : Fin 17), (1 : Fin 17)), ((5 : Fin 17), (2 : Fin 17)), ((5 : Fin 17), (3 : Fin 17)), ((5 : Fin 17), (4 : Fin 17)), ((5 : Fin 17), (6 : Fin 17)), ((5 : Fin 17), (7 : Fin 17)), ((5 : Fin 17), (8 : Fin 17)), ((5 : Fin 17), (9 : Fin 17)), ((5 : Fin 17), (11 : Fin 17)), ((5 : Fin 17), (13 : Fin 17)), ((5 : Fin 17), (15 : Fin 17)), ((6 : Fin 17), (0 : Fin 17)), ((6 : Fin 17), (1 : Fin 17)), ((6 : Fin 17), (2 : Fin 17)), ((6 : Fin 17), (3 : Fin 17)), ((6 : Fin 17), (4 : Fin 17)), ((6 : Fin 17), (5 : Fin 17)), ((6 : Fin 17), (7 : Fin 17)), ((6 : Fin 17), (8 : Fin 17)), ((6 : Fin 17), (9 : Fin 17)), ((6 : Fin 17), (10 : Fin 17)), ((6 : Fin 17), (12 : Fin 17)), ((6 : Fin 17), (14 : Fin 17)), ((7 : Fin 17), (0 : Fin 17)), ((7 : Fin 17), (3 : Fin 17)), ((7 : Fin 17), (4 : Fin 17)), ((7 : Fin 17), (5 : Fin 17)), ((7 : Fin 17), (6 : Fin 17)), ((7 : Fin 17), (12 : Fin 17)), ((7 : Fin 17), (13 : Fin 17)), ((7 : Fin 17), (14 : Fin 17)), ((7 : Fin 17), (15 : Fin 17)), ((7 : Fin 17), (16 : Fin 17)), ((8 : Fin 17), (0 : Fin 17)), ((8 : Fin 17), (2 : Fin 17)), ((8 : Fin 17), (4 : Fin 17)), ((8 : Fin 17), (5 : Fin 17)), ((8 : Fin 17), (6 : Fin 17)), ((8 : Fin 17), (10 : Fin 17)), ((8 : Fin 17), (11 : Fin 17)), ((8 : Fin 17), (14 : Fin 17)), ((8 : Fin 17), (15 : Fin 17)), ((8 : Fin 17), (16 : Fin 17)), ((9 : Fin 17), (0 : Fin 17)), ((9 : Fin 17), (2 : Fin 17)), ((9 : Fin 17), (3 : Fin 17)), ((9 : Fin 17), (5 : Fin 17)), ((9 : Fin 17), (6 : Fin 17)), ((9 : Fin 17), (10 : Fin 17)), ((9 : Fin 17), (11 : Fin 17)), ((9 : Fin 17), (12 : Fin 17)), ((9 : Fin 17), (13 : Fin 17)), ((9 : Fin 17), (16 : Fin 17)), ((10 : Fin 17), (0 : Fin 17)), ((10 : Fin 17), (1 : Fin 17)), ((10 : Fin 17), (3 : Fin 17)), ((10 : Fin 17), (4 : Fin 17)), ((10 : Fin 17), (6 : Fin 17)), ((10 : Fin 17), (8 : Fin 17)), ((10 : Fin 17), (9 : Fin 17)), ((10 : Fin 17), (13 : Fin 17)), ((10 : Fin 17), (15 : Fin 17)), ((11 : Fin 17), (0 : Fin 17)), ((11 : Fin 17), (1 : Fin 17)), ((11 : Fin 17), (3 : Fin 17)), ((11 : Fin 17), (4 : Fin 17)), ((11 : Fin 17), (5 : Fin 17)), ((11 : Fin 17), (8 : Fin 17)), ((11 : Fin 17), (9 : Fin 17)), ((11 : Fin 17), (12 : Fin 17)), ((11 : Fin 17), (14 : Fin 17)), ((12 : Fin 17), (0 : Fin 17)), ((12 : Fin 17), (1 : Fin 17)), ((12 : Fin 17), (2 : Fin 17)), ((12 : Fin 17), (4 : Fin 17)), ((12 : Fin 17), (6 : Fin 17)), ((12 : Fin 17), (7 : Fin 17)), ((12 : Fin 17), (9 : Fin 17)), ((12 : Fin 17), (11 : Fin 17)), ((12 : Fin 17), (15 : Fin 17)), ((13 : Fin 17), (0 : Fin 17)), ((13 : Fin 17), (1 : Fin 17)), ((13 : Fin 17), (2 : Fin 17)), ((13 : Fin 17), (4 : Fin 17)), ((13 : Fin 17), (5 : Fin 17)), ((13 : Fin 17), (7 : Fin 17)), ((13 : Fin 17), (9 : Fin 17)), ((13 : Fin 17), (10 : Fin 17)), ((13 : Fin 17), (14 : Fin 17)), ((14 : Fin 17), (0 : Fin 17)), ((14 : Fin 17), (1 : Fin 17)), ((14 : Fin 17), (2 : Fin 17)), ((14 : Fin 17), (3 : Fin 17)), ((14 : Fin 17), (6 : Fin 17)), ((14 : Fin 17), (7 : Fin 17)), ((14 : Fin 17), (8 : Fin 17)), ((14 : Fin 17), (11 : Fin 17)), ((14 : Fin 17), (13 : Fin 17)), ((15 : Fin 17), (0 : Fin 17)), ((15 : Fin 17), (1 : Fin 17)), ((15 : Fin 17), (2 : Fin 17)), ((15 : Fin 17), (3 : Fin 17)), ((15 : Fin 17), (5 : Fin 17)), ((15 : Fin 17), (7 : Fin 17)), ((15 : Fin 17), (8 : Fin 17)), ((15 : Fin 17), (10 : Fin 17)), ((15 : Fin 17), (12 : Fin 17)), ((16 : Fin 17), (0 : Fin 17)), ((16 : Fin 17), (1 : Fin 17)), ((16 : Fin 17), (2 : Fin 17)), ((16 : Fin 17), (3 : Fin 17)), ((16 : Fin 17), (4 : Fin 17)), ((16 : Fin 17), (7 : Fin 17)), ((16 : Fin 17), (8 : Fin 17)), ((16 : Fin 17), (9 : Fin 17))]

theorem base0_0032_unknowns : base0_0032.unknownList = base0_0032_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0032_leaf : List (Row 17 × ℤ) :=
  [
    (.pos (.cap 0), 36), (.pos (.cap 1), 18), (.pos (.cap 2), 2),
    (.pos (.cap 3), 2), (.pos (.cap 4), 2), (.pos (.cap 5), 4),
    (.pos (.cap 6), 4), (.pos (.cap 16), 20), (.pos (.paircap 10 13), 2),
    (.pos (.paircap 10 15), 2), (.pos (.paircap 11 12), 2), (.pos (.paircap 11 14), 2),
    (.pos (.paircap 12 15), 2), (.pos (.paircap 13 14), 2), (.pos (.floor {0, 1} [0, 1, 2, 7]), 16),
    (.pos (.floor {0, 2} [0, 1, 3, 8]), 16), (.pos (.floor {0, 3} [0, 1, 4, 9]), 16), (.pos (.floor {1, 4} [0, 2, 5, 10]), 2),
    (.pos (.floor {1, 5} [0, 2, 6, 11]), 2), (.pos (.floor {2, 4} [0, 3, 5, 12]), 2), (.pos (.floor {2, 5} [0, 3, 6, 13]), 2),
    (.pos (.floor {3, 4} [0, 4, 5, 14]), 2), (.pos (.floor {3, 5} [0, 4, 6, 15]), 2), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 2),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9]), 2), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 8, 9]), 2), (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 10, 11, 12, 13, 16]), 2),
    (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 10, 11, 14, 15, 16]), 2), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 12, 13, 14, 15, 16]), 2), (.pos (.contact 0 2), 5),
    (.pos (.contact 0 3), 5), (.pos (.contact 0 4), 5), (.pos (.contact 0 5), 3),
    (.pos (.contact 0 6), 3), (.pos (.nosilent 0 7 1 2), 11), (.pos (.nosilent 0 8 1 3), 11),
    (.pos (.nosilent 0 9 1 4), 11), (.pos (.pair 5 6 (some 16 : Option (Fin 17))), 2), (.pos (.sees 0 1 [2, 7, 10, 11]), 5),
    (.pos (.sees 0 2 [3, 8, 12, 13]), 5), (.pos (.sees 0 3 [4, 9, 14, 15]), 5), (.pos (.sees 0 4 [5, 10, 12, 14, 16]), 25),
    (.pos (.sees 0 5 [6, 11, 13, 15, 16]), 25), (.pos (.sees 1 4 [5, 10, 12, 14, 16]), 18), (.pos (.sees 1 5 [6, 11, 13, 15, 16]), 18),
    (.pos (.sees 5 0 [1, 7, 8, 9]), 4), (.pos (.sees 6 0 [1, 7, 8, 9]), 4), (.pos (.sees 16 0 [1, 7, 8, 9]), 2),
    (.pos (.sees 16 1 [2, 7, 10, 11]), 18), (.pos (.sees 16 2 [3, 8, 12, 13]), 18), (.pos (.sees 16 3 [4, 9, 14, 15]), 18)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0032_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [135], [267], [531], [1061], [2117], [4137], [8265], [16433], [32849], [399], [663], [795], [81005], [117877], [127097], [], [], [], [], [], [], [], [], [], [3204], [12552], [49680], [87072], [108608], [87072], [108608], [898], [898], [898], [3204], [12552], [49680]]

/-- The masks are those of the entries. -/
theorem base0_0032_leafM_ok : base0_0032_leafM = base0_0032_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0032_plainE : base0_0032.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0032_inj : Function.Injective base0_0032.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0032_ok : Leaf.okPart base0_0032 [] base0_0032_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0032_chunk0 : Leaf.unkPartM base0_0032_leaf base0_0032_leafM (List.take 32 base0_0032_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0032_chunk1 : Leaf.unkPartM base0_0032_leaf base0_0032_leafM (List.take 32 (List.drop 32 base0_0032_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0032_chunk2 : Leaf.unkPartM base0_0032_leaf base0_0032_leafM (List.take 32 (List.drop 64 base0_0032_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0032_chunk3 : Leaf.unkPartM base0_0032_leaf base0_0032_leafM (List.take 32 (List.drop 96 base0_0032_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0032_chunk4 : Leaf.unkPartM base0_0032_leaf base0_0032_leafM (List.take 32 (List.drop 128 base0_0032_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0032_chunk5 : Leaf.unkPartM base0_0032_leaf base0_0032_leafM (List.take 32 (List.drop 160 base0_0032_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0032_rest : Leaf.restPart base0_0032 base0_0032_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0032_checked : Leaf.check base0_0032 [] base0_0032_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0032) (ok := base0_0032_leaf) (chunks := [(List.take 32 base0_0032_U), (List.take 32 (List.drop 32 base0_0032_U)), (List.take 32 (List.drop 64 base0_0032_U)), (List.take 32 (List.drop 96 base0_0032_U)), (List.take 32 (List.drop 128 base0_0032_U)), (List.take 32 (List.drop 160 base0_0032_U))]) base0_0032_ok rfl ?_ base0_0032_leafM_ok ?_ base0_0032_rest
  · rw [base0_0032_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0032_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0032_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0032_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0032_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0032_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0032_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 33. A private group that is empty is not listed. -/
def base0_0033 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {0, 4}, {1, 2}, {1, 4}, {2, 4}, {3, 5}, {4, 5}],
   [8, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0033_nz : NeZero base0_0033.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0033_U : List (Fin base0_0033.n × Fin base0_0033.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (14 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (10 : Fin 15))]

theorem base0_0033_unknowns : base0_0033.unknownList = base0_0033_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0033_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 7), (.pos (.cap 1), 2), (.pos (.cap 2), 2),
    (.pos (.cap 3), 2), (.pos (.cap 5), 2), (.pos (.cap 6), 2),
    (.pos (.paircap 4 6), 4), (.pos (.paircap 7 14), 2), (.pos (.impossibleFloor {3, 5} [0, 4, 6, 13]), 7),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8, 10]), 2), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8, 9, 12]), 2), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 13]), 2),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10, 11, 12]), 2), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 13]), 2), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 13]), 2),
    (.pos (.floor {0, 1, 4, 5} [0, 1, 2, 5, 6, 7, 9, 11, 14]), 2), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 3),
    (.pos (.nosilent 0 8 1 3), 3), (.pos (.nosilent 0 10 2 3), 3), (.pos (.pair 5 6 (some 14 : Option (Fin 15))), 2),
    (.pos (.sees 0 4 [5, 9, 11, 12, 14]), 3), (.pos (.sees 0 5 [6, 13, 14]), 1), (.pos (.sees 5 3 [4, 13]), 2),
    (.pos (.sees 6 2 [3, 8, 10, 12]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0033_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [1423], [4907], [8275], [7213], [8277], [8281], [19175], [], [], [], [], [], [], [], [], [23072], [24640], [8208], [5384]]

/-- The masks are those of the entries. -/
theorem base0_0033_leafM_ok : base0_0033_leafM = base0_0033_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0033_plainE : base0_0033.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0033_inj : Function.Injective base0_0033.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0033_ok : Leaf.okPart base0_0033 [] base0_0033_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0033_chunk0 : Leaf.unkPartM base0_0033_leaf base0_0033_leafM (List.take 32 base0_0033_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0033_chunk1 : Leaf.unkPartM base0_0033_leaf base0_0033_leafM (List.take 32 (List.drop 32 base0_0033_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0033_chunk2 : Leaf.unkPartM base0_0033_leaf base0_0033_leafM (List.take 32 (List.drop 64 base0_0033_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0033_chunk3 : Leaf.unkPartM base0_0033_leaf base0_0033_leafM (List.take 32 (List.drop 96 base0_0033_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0033_chunk4 : Leaf.unkPartM base0_0033_leaf base0_0033_leafM (List.take 32 (List.drop 128 base0_0033_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0033_rest : Leaf.restPart base0_0033 base0_0033_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0033_checked : Leaf.check base0_0033 [] base0_0033_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0033) (ok := base0_0033_leaf) (chunks := [(List.take 32 base0_0033_U), (List.take 32 (List.drop 32 base0_0033_U)), (List.take 32 (List.drop 64 base0_0033_U)), (List.take 32 (List.drop 96 base0_0033_U)), (List.take 32 (List.drop 128 base0_0033_U))]) base0_0033_ok rfl ?_ base0_0033_leafM_ok ?_ base0_0033_rest
  · rw [base0_0033_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0033_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0033_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0033_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0033_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0033_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 34. A private group that is empty is not listed. -/
def base0_0034 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {0, 4}, {1, 2}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0034_nz : NeZero base0_0034.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0034_U : List (Fin base0_0034.n × Fin base0_0034.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (9 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (7 : Fin 16)), ((3 : Fin 16), (9 : Fin 16)), ((3 : Fin 16), (11 : Fin 16)), ((3 : Fin 16), (13 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (8 : Fin 16)), ((4 : Fin 16), (9 : Fin 16)), ((4 : Fin 16), (10 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (12 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (8 : Fin 16)), ((5 : Fin 16), (10 : Fin 16)), ((5 : Fin 16), (12 : Fin 16)), ((5 : Fin 16), (14 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (11 : Fin 16)), ((6 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (3 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((7 : Fin 16), (15 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (4 : Fin 16)), ((8 : Fin 16), (5 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (11 : Fin 16)), ((8 : Fin 16), (13 : Fin 16)), ((8 : Fin 16), (14 : Fin 16)), ((8 : Fin 16), (15 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (2 : Fin 16)), ((9 : Fin 16), (3 : Fin 16)), ((9 : Fin 16), (4 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (10 : Fin 16)), ((9 : Fin 16), (12 : Fin 16)), ((9 : Fin 16), (14 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (4 : Fin 16)), ((10 : Fin 16), (5 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (9 : Fin 16)), ((10 : Fin 16), (13 : Fin 16)), ((10 : Fin 16), (14 : Fin 16)), ((10 : Fin 16), (15 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (3 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (6 : Fin 16)), ((11 : Fin 16), (8 : Fin 16)), ((11 : Fin 16), (12 : Fin 16)), ((11 : Fin 16), (14 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (4 : Fin 16)), ((12 : Fin 16), (5 : Fin 16)), ((12 : Fin 16), (7 : Fin 16)), ((12 : Fin 16), (9 : Fin 16)), ((12 : Fin 16), (11 : Fin 16)), ((12 : Fin 16), (13 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (3 : Fin 16)), ((13 : Fin 16), (6 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (8 : Fin 16)), ((13 : Fin 16), (10 : Fin 16)), ((13 : Fin 16), (12 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (5 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (8 : Fin 16)), ((14 : Fin 16), (9 : Fin 16)), ((14 : Fin 16), (10 : Fin 16)), ((14 : Fin 16), (11 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (7 : Fin 16)), ((15 : Fin 16), (8 : Fin 16)), ((15 : Fin 16), (10 : Fin 16))]

theorem base0_0034_unknowns : base0_0034.unknownList = base0_0034_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0034_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 12), (.pos (.cap 1), 4), (.pos (.cap 2), 4),
    (.pos (.cap 3), 4), (.pos (.cap 4), 6), (.pos (.cap 5), 2),
    (.pos (.cap 13), 1), (.pos (.paircap 5 7), 2), (.pos (.paircap 7 13), 2),
    (.pos (.floor {0, 2} [0, 1, 3, 8]), 3), (.pos (.floor {1, 2} [0, 2, 3, 10]), 1), (.pos (.floor {3, 5} [0, 4, 6, 14]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8, 10]), 4), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9, 11]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 9, 13]), 1),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 10]), 2), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 11, 13]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 12, 14]), 4),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14, 15]), 1), (.pos (.floor {0, 1, 3, 4} [0, 1, 2, 4, 5, 7, 9, 11, 13]), 3), (.pos (.floor {0, 2, 3, 4} [0, 1, 3, 4, 5, 8, 9, 13]), 1),
    (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 10, 11, 13]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 4), 3), (.pos (.nosilent 0 7 1 2), 2), (.pos (.nosilent 0 8 1 3), 3),
    (.pos (.pair 1 4 (none : Option (Fin 16))), 4), (.pos (.nosilent 0 10 2 3), 3), (.pos (.pair 2 4 (none : Option (Fin 16))), 2),
    (.pos (.sees 0 0 [1, 7, 8, 9]), 1), (.pos (.sees 0 1 [2, 7, 10, 11]), 1), (.pos (.sees 0 4 [5, 9, 11, 13, 15]), 5),
    (.pos (.sees 0 5 [6, 12, 14, 15]), 6), (.pos (.sees 1 5 [6, 12, 14, 15]), 4), (.pos (.sees 2 5 [6, 12, 14, 15]), 4),
    (.pos (.sees 3 4 [5, 9, 11, 13, 15]), 3), (.pos (.sees 4 0 [1, 7, 8, 9]), 1), (.pos (.sees 4 1 [2, 7, 10, 11]), 1),
    (.pos (.sees 4 2 [3, 8, 10, 12]), 2), (.pos (.sees 5 2 [3, 8, 10, 12]), 1), (.pos (.sees 5 5 [6, 12, 14, 15]), 1),
    (.pos (.sees 15 3 [4, 13, 14]), 5)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0034_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [267], [1037], [16465], [1423], [2727], [8755], [1053], [10293], [20569], [57457], [10935], [9019], [11325], [], [], [], [], [], [], [], [], [898], [3204], [43552], [53312], [53312], [53312], [43552], [898], [3204], [5384], [5384], [53312], [24592]]

/-- The masks are those of the entries. -/
theorem base0_0034_leafM_ok : base0_0034_leafM = base0_0034_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0034_plainE : base0_0034.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0034_inj : Function.Injective base0_0034.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0034_ok : Leaf.okPart base0_0034 [] base0_0034_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0034_chunk0 : Leaf.unkPartM base0_0034_leaf base0_0034_leafM (List.take 32 base0_0034_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0034_chunk1 : Leaf.unkPartM base0_0034_leaf base0_0034_leafM (List.take 32 (List.drop 32 base0_0034_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0034_chunk2 : Leaf.unkPartM base0_0034_leaf base0_0034_leafM (List.take 32 (List.drop 64 base0_0034_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0034_chunk3 : Leaf.unkPartM base0_0034_leaf base0_0034_leafM (List.take 32 (List.drop 96 base0_0034_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0034_chunk4 : Leaf.unkPartM base0_0034_leaf base0_0034_leafM (List.take 32 (List.drop 128 base0_0034_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0034_chunk5 : Leaf.unkPartM base0_0034_leaf base0_0034_leafM (List.take 32 (List.drop 160 base0_0034_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0034_rest : Leaf.restPart base0_0034 base0_0034_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0034_checked : Leaf.check base0_0034 [] base0_0034_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0034) (ok := base0_0034_leaf) (chunks := [(List.take 32 base0_0034_U), (List.take 32 (List.drop 32 base0_0034_U)), (List.take 32 (List.drop 64 base0_0034_U)), (List.take 32 (List.drop 96 base0_0034_U)), (List.take 32 (List.drop 128 base0_0034_U)), (List.take 32 (List.drop 160 base0_0034_U))]) base0_0034_ok rfl ?_ base0_0034_leafM_ok ?_ base0_0034_rest
  · rw [base0_0034_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0034_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0034_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0034_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0034_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0034_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0034_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 35. A private group that is empty is not listed. -/
def base0_0035 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {0, 4}, {1, 3}, {1, 4}, {2, 3}, {2, 5}, {3, 5}, {4, 5}],
   [8, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0035_nz : NeZero base0_0035.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0035_U : List (Fin base0_0035.n × Fin base0_0035.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (9 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (7 : Fin 16)), ((3 : Fin 16), (9 : Fin 16)), ((3 : Fin 16), (10 : Fin 16)), ((3 : Fin 16), (11 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (8 : Fin 16)), ((4 : Fin 16), (9 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (13 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (8 : Fin 16)), ((5 : Fin 16), (10 : Fin 16)), ((5 : Fin 16), (12 : Fin 16)), ((5 : Fin 16), (13 : Fin 16)), ((5 : Fin 16), (14 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (11 : Fin 16)), ((6 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (3 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((7 : Fin 16), (15 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (4 : Fin 16)), ((8 : Fin 16), (5 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (10 : Fin 16)), ((8 : Fin 16), (11 : Fin 16)), ((8 : Fin 16), (14 : Fin 16)), ((8 : Fin 16), (15 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (2 : Fin 16)), ((9 : Fin 16), (3 : Fin 16)), ((9 : Fin 16), (4 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (10 : Fin 16)), ((9 : Fin 16), (12 : Fin 16)), ((9 : Fin 16), (13 : Fin 16)), ((9 : Fin 16), (14 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (3 : Fin 16)), ((10 : Fin 16), (5 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (8 : Fin 16)), ((10 : Fin 16), (9 : Fin 16)), ((10 : Fin 16), (13 : Fin 16)), ((10 : Fin 16), (15 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (3 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (6 : Fin 16)), ((11 : Fin 16), (8 : Fin 16)), ((11 : Fin 16), (12 : Fin 16)), ((11 : Fin 16), (13 : Fin 16)), ((11 : Fin 16), (14 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (5 : Fin 16)), ((12 : Fin 16), (6 : Fin 16)), ((12 : Fin 16), (7 : Fin 16)), ((12 : Fin 16), (9 : Fin 16)), ((12 : Fin 16), (11 : Fin 16)), ((12 : Fin 16), (15 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (4 : Fin 16)), ((13 : Fin 16), (5 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (9 : Fin 16)), ((13 : Fin 16), (10 : Fin 16)), ((13 : Fin 16), (11 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (5 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (8 : Fin 16)), ((14 : Fin 16), (9 : Fin 16)), ((14 : Fin 16), (11 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (7 : Fin 16)), ((15 : Fin 16), (8 : Fin 16)), ((15 : Fin 16), (10 : Fin 16)), ((15 : Fin 16), (12 : Fin 16))]

theorem base0_0035_unknowns : base0_0035.unknownList = base0_0035_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0035_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 9), (.pos (.cap 1), 3),
    (.pos (.cap 2), 3), (.pos (.cap 3), 3), (.pos (.cap 4), 3),
    (.pos (.cap 5), 3), (.pos (.cap 6), 3), (.pos (.cap 9), 1),
    (.pos (.cap 11), 1), (.pos (.cap 13), 1), (.pos (.cap 14), 1),
    (.pos (.cap 15), 2), (.pos (.paircap 5 7), 1), (.pos (.paircap 6 12), 1),
    (.pos (.paircap 7 12), 1), (.pos (.paircap 8 10), 1), (.pos (.floor {0, 2} [0, 1, 3, 8]), 1),
    (.pos (.floor {1, 3} [0, 2, 4, 10]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 10]), 1),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9, 11]), 2), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 8, 12]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8, 9]), 1),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 10, 12]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10, 14]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 12, 13, 14]), 2),
    (.pos (.floor {0, 1, 4, 5} [0, 1, 2, 5, 6, 7, 9, 11, 15]), 1), (.pos (.floor {0, 2, 4, 5} [0, 1, 3, 5, 6, 8, 9, 13, 15]), 1), (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 11, 13, 15]), 1),
    (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 10, 11, 14, 15]), 1), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 12, 13, 14, 15]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 6), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1),
    (.pos (.pair 1 4 (none : Option (Fin 16))), 1), (.pos (.sees 0 0 [1, 7, 8, 9]), 1), (.pos (.sees 0 1 [2, 7, 10, 11]), 1),
    (.pos (.sees 0 2 [3, 8, 12, 13]), 1), (.pos (.sees 0 3 [4, 10, 12, 14]), 2), (.pos (.sees 0 4 [5, 9, 11, 15]), 3),
    (.pos (.sees 0 5 [6, 13, 14, 15]), 2), (.pos (.sees 1 3 [4, 10, 12, 14]), 1), (.pos (.sees 1 5 [6, 13, 14, 15]), 2),
    (.pos (.sees 2 2 [3, 8, 12, 13]), 1), (.pos (.sees 2 5 [6, 13, 14, 15]), 1), (.pos (.sees 3 1 [2, 7, 10, 11]), 1),
    (.pos (.sees 3 4 [5, 9, 11, 15]), 1), (.pos (.sees 4 0 [1, 7, 8, 9]), 1), (.pos (.sees 4 4 [5, 9, 11, 15]), 2),
    (.pos (.sees 5 3 [4, 10, 12, 14]), 1), (.pos (.sees 6 0 [1, 7, 8, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0035_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [267], [1045], [399], [1175], [2727], [4379], [811], [5149], [17493], [28761], [35559], [41835], [43117], [52341], [61561], [], [], [], [], [], [898], [3204], [12552], [21520], [35360], [57408], [21520], [57408], [12552], [57408], [3204], [35360], [898], [35360], [21520], [898]]

/-- The masks are those of the entries. -/
theorem base0_0035_leafM_ok : base0_0035_leafM = base0_0035_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0035_plainE : base0_0035.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0035_inj : Function.Injective base0_0035.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0035_ok : Leaf.okPart base0_0035 [] base0_0035_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0035_chunk0 : Leaf.unkPartM base0_0035_leaf base0_0035_leafM (List.take 32 base0_0035_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0035_chunk1 : Leaf.unkPartM base0_0035_leaf base0_0035_leafM (List.take 32 (List.drop 32 base0_0035_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0035_chunk2 : Leaf.unkPartM base0_0035_leaf base0_0035_leafM (List.take 32 (List.drop 64 base0_0035_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0035_chunk3 : Leaf.unkPartM base0_0035_leaf base0_0035_leafM (List.take 32 (List.drop 96 base0_0035_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0035_chunk4 : Leaf.unkPartM base0_0035_leaf base0_0035_leafM (List.take 32 (List.drop 128 base0_0035_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0035_chunk5 : Leaf.unkPartM base0_0035_leaf base0_0035_leafM (List.take 32 (List.drop 160 base0_0035_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0035_rest : Leaf.restPart base0_0035 base0_0035_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0035_checked : Leaf.check base0_0035 [] base0_0035_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0035) (ok := base0_0035_leaf) (chunks := [(List.take 32 base0_0035_U), (List.take 32 (List.drop 32 base0_0035_U)), (List.take 32 (List.drop 64 base0_0035_U)), (List.take 32 (List.drop 96 base0_0035_U)), (List.take 32 (List.drop 128 base0_0035_U)), (List.take 32 (List.drop 160 base0_0035_U))]) base0_0035_ok rfl ?_ base0_0035_leafM_ok ?_ base0_0035_rest
  · rw [base0_0035_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0035_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0035_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0035_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0035_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0035_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0035_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 36. A private group that is empty is not listed. -/
def base0_0036 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {0, 4}, {1, 3}, {1, 4}, {2, 4}, {2, 5}, {3, 5}, {4, 5}],
   [8, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0036_nz : NeZero base0_0036.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0036_U : List (Fin base0_0036.n × Fin base0_0036.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (9 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (7 : Fin 16)), ((3 : Fin 16), (9 : Fin 16)), ((3 : Fin 16), (10 : Fin 16)), ((3 : Fin 16), (11 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (8 : Fin 16)), ((4 : Fin 16), (9 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (12 : Fin 16)), ((4 : Fin 16), (13 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (8 : Fin 16)), ((5 : Fin 16), (10 : Fin 16)), ((5 : Fin 16), (13 : Fin 16)), ((5 : Fin 16), (14 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (11 : Fin 16)), ((6 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (3 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((7 : Fin 16), (15 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (4 : Fin 16)), ((8 : Fin 16), (5 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (10 : Fin 16)), ((8 : Fin 16), (11 : Fin 16)), ((8 : Fin 16), (14 : Fin 16)), ((8 : Fin 16), (15 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (2 : Fin 16)), ((9 : Fin 16), (3 : Fin 16)), ((9 : Fin 16), (4 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (10 : Fin 16)), ((9 : Fin 16), (13 : Fin 16)), ((9 : Fin 16), (14 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (3 : Fin 16)), ((10 : Fin 16), (5 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (8 : Fin 16)), ((10 : Fin 16), (9 : Fin 16)), ((10 : Fin 16), (12 : Fin 16)), ((10 : Fin 16), (13 : Fin 16)), ((10 : Fin 16), (15 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (3 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (6 : Fin 16)), ((11 : Fin 16), (8 : Fin 16)), ((11 : Fin 16), (13 : Fin 16)), ((11 : Fin 16), (14 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (4 : Fin 16)), ((12 : Fin 16), (6 : Fin 16)), ((12 : Fin 16), (7 : Fin 16)), ((12 : Fin 16), (10 : Fin 16)), ((12 : Fin 16), (14 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (4 : Fin 16)), ((13 : Fin 16), (5 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (9 : Fin 16)), ((13 : Fin 16), (10 : Fin 16)), ((13 : Fin 16), (11 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (5 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (8 : Fin 16)), ((14 : Fin 16), (9 : Fin 16)), ((14 : Fin 16), (11 : Fin 16)), ((14 : Fin 16), (12 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (7 : Fin 16)), ((15 : Fin 16), (8 : Fin 16)), ((15 : Fin 16), (10 : Fin 16))]

theorem base0_0036_unknowns : base0_0036.unknownList = base0_0036_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0036_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.cap 6), 1), (.pos (.paircap 8 10), 1), (.pos (.paircap 11 13), 1),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9, 11]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8, 9, 12]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10, 14]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 13, 14]), 1), (.pos (.floor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8, 10]), 1), (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 11, 12, 13, 15]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 8 1 3), 1), (.pos (.pair 1 4 (none : Option (Fin 16))), 1), (.pos (.nosilent 0 10 2 4), 1),
    (.pos (.pair 5 6 (some 15 : Option (Fin 16))), 1), (.pos (.sees 0 4 [5, 9, 11, 12, 15]), 1), (.pos (.sees 0 5 [6, 13, 14, 15]), 1),
    (.pos (.sees 1 5 [6, 13, 14, 15]), 1), (.pos (.sees 4 4 [5, 9, 11, 12, 15]), 1), (.pos (.sees 5 3 [4, 10, 14]), 1),
    (.pos (.sees 6 0 [1, 7, 8, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0036_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [2727], [4907], [17493], [24665], [1439], [47213], [], [], [], [], [], [], [], [39456], [57408], [57408], [39456], [17424], [898]]

/-- The masks are those of the entries. -/
theorem base0_0036_leafM_ok : base0_0036_leafM = base0_0036_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0036_plainE : base0_0036.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0036_inj : Function.Injective base0_0036.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0036_ok : Leaf.okPart base0_0036 [] base0_0036_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0036_chunk0 : Leaf.unkPartM base0_0036_leaf base0_0036_leafM (List.take 32 base0_0036_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0036_chunk1 : Leaf.unkPartM base0_0036_leaf base0_0036_leafM (List.take 32 (List.drop 32 base0_0036_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0036_chunk2 : Leaf.unkPartM base0_0036_leaf base0_0036_leafM (List.take 32 (List.drop 64 base0_0036_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0036_chunk3 : Leaf.unkPartM base0_0036_leaf base0_0036_leafM (List.take 32 (List.drop 96 base0_0036_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0036_chunk4 : Leaf.unkPartM base0_0036_leaf base0_0036_leafM (List.take 32 (List.drop 128 base0_0036_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0036_chunk5 : Leaf.unkPartM base0_0036_leaf base0_0036_leafM (List.take 32 (List.drop 160 base0_0036_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0036_rest : Leaf.restPart base0_0036 base0_0036_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0036_checked : Leaf.check base0_0036 [] base0_0036_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0036) (ok := base0_0036_leaf) (chunks := [(List.take 32 base0_0036_U), (List.take 32 (List.drop 32 base0_0036_U)), (List.take 32 (List.drop 64 base0_0036_U)), (List.take 32 (List.drop 96 base0_0036_U)), (List.take 32 (List.drop 128 base0_0036_U)), (List.take 32 (List.drop 160 base0_0036_U))]) base0_0036_ok rfl ?_ base0_0036_leafM_ok ?_ base0_0036_rest
  · rw [base0_0036_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0036_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0036_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0036_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0036_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0036_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0036_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 37. A private group that is empty is not listed. -/
def base0_0037 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {0, 4}, {1, 3}, {1, 5}, {2, 3}, {2, 5}, {3, 4}, {4, 5}],
   [8, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0037_nz : NeZero base0_0037.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0037_U : List (Fin base0_0037.n × Fin base0_0037.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (9 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (7 : Fin 16)), ((3 : Fin 16), (9 : Fin 16)), ((3 : Fin 16), (10 : Fin 16)), ((3 : Fin 16), (11 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (8 : Fin 16)), ((4 : Fin 16), (9 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (13 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (8 : Fin 16)), ((5 : Fin 16), (10 : Fin 16)), ((5 : Fin 16), (11 : Fin 16)), ((5 : Fin 16), (12 : Fin 16)), ((5 : Fin 16), (13 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (12 : Fin 16)), ((6 : Fin 16), (14 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (3 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((7 : Fin 16), (15 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (4 : Fin 16)), ((8 : Fin 16), (5 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (10 : Fin 16)), ((8 : Fin 16), (11 : Fin 16)), ((8 : Fin 16), (14 : Fin 16)), ((8 : Fin 16), (15 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (2 : Fin 16)), ((9 : Fin 16), (3 : Fin 16)), ((9 : Fin 16), (4 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (10 : Fin 16)), ((9 : Fin 16), (11 : Fin 16)), ((9 : Fin 16), (12 : Fin 16)), ((9 : Fin 16), (13 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (3 : Fin 16)), ((10 : Fin 16), (5 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (8 : Fin 16)), ((10 : Fin 16), (9 : Fin 16)), ((10 : Fin 16), (13 : Fin 16)), ((10 : Fin 16), (15 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (3 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (5 : Fin 16)), ((11 : Fin 16), (8 : Fin 16)), ((11 : Fin 16), (9 : Fin 16)), ((11 : Fin 16), (12 : Fin 16)), ((11 : Fin 16), (14 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (5 : Fin 16)), ((12 : Fin 16), (6 : Fin 16)), ((12 : Fin 16), (7 : Fin 16)), ((12 : Fin 16), (9 : Fin 16)), ((12 : Fin 16), (11 : Fin 16)), ((12 : Fin 16), (15 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (4 : Fin 16)), ((13 : Fin 16), (5 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (9 : Fin 16)), ((13 : Fin 16), (10 : Fin 16)), ((13 : Fin 16), (14 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (6 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (8 : Fin 16)), ((14 : Fin 16), (11 : Fin 16)), ((14 : Fin 16), (13 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (7 : Fin 16)), ((15 : Fin 16), (8 : Fin 16)), ((15 : Fin 16), (10 : Fin 16)), ((15 : Fin 16), (12 : Fin 16))]

theorem base0_0037_unknowns : base0_0037.unknownList = base0_0037_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0037_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 7), (.pos (.cap 1), 2), (.pos (.cap 2), 2),
    (.pos (.cap 3), 2), (.pos (.cap 4), 2), (.pos (.paircap 7 12), 2),
    (.pos (.paircap 8 10), 2), (.pos (.floor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {0, 2} [0, 1, 3, 8]), 2),
    (.pos (.floor {1, 3} [0, 2, 4, 10]), 2), (.pos (.floor {2, 3} [0, 3, 4, 12]), 2), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 9, 14]), 2),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 11, 13]), 2), (.pos (.floor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8, 10, 12]), 2), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 5), 1), (.pos (.contact 0 6), 2), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 8 1 3), 2), (.pos (.nosilent 0 10 2 4), 1), (.pos (.nosilent 0 12 3 4), 2),
    (.pos (.sees 0 0 [1, 7, 8, 9]), 1), (.pos (.sees 0 1 [2, 7, 10, 11]), 1), (.pos (.sees 0 3 [4, 10, 12, 14]), 1),
    (.pos (.sees 0 4 [5, 9, 14, 15]), 4), (.pos (.sees 0 5 [6, 11, 13, 15]), 3), (.pos (.sees 1 5 [6, 11, 13, 15]), 2),
    (.pos (.sees 2 4 [5, 9, 14, 15]), 2), (.pos (.sees 3 4 [5, 9, 14, 15]), 2), (.pos (.sees 4 5 [6, 11, 13, 15]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0037_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [135], [267], [1045], [4121], [16947], [10317], [5535], [], [], [], [], [], [], [], [898], [3204], [21520], [49696], [43072], [43072], [49696], [49696], [43072]]

/-- The masks are those of the entries. -/
theorem base0_0037_leafM_ok : base0_0037_leafM = base0_0037_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0037_plainE : base0_0037.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0037_inj : Function.Injective base0_0037.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0037_ok : Leaf.okPart base0_0037 [] base0_0037_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0037_chunk0 : Leaf.unkPartM base0_0037_leaf base0_0037_leafM (List.take 32 base0_0037_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0037_chunk1 : Leaf.unkPartM base0_0037_leaf base0_0037_leafM (List.take 32 (List.drop 32 base0_0037_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0037_chunk2 : Leaf.unkPartM base0_0037_leaf base0_0037_leafM (List.take 32 (List.drop 64 base0_0037_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0037_chunk3 : Leaf.unkPartM base0_0037_leaf base0_0037_leafM (List.take 32 (List.drop 96 base0_0037_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0037_chunk4 : Leaf.unkPartM base0_0037_leaf base0_0037_leafM (List.take 32 (List.drop 128 base0_0037_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0037_chunk5 : Leaf.unkPartM base0_0037_leaf base0_0037_leafM (List.take 32 (List.drop 160 base0_0037_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0037_rest : Leaf.restPart base0_0037 base0_0037_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0037_checked : Leaf.check base0_0037 [] base0_0037_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0037) (ok := base0_0037_leaf) (chunks := [(List.take 32 base0_0037_U), (List.take 32 (List.drop 32 base0_0037_U)), (List.take 32 (List.drop 64 base0_0037_U)), (List.take 32 (List.drop 96 base0_0037_U)), (List.take 32 (List.drop 128 base0_0037_U)), (List.take 32 (List.drop 160 base0_0037_U))]) base0_0037_ok rfl ?_ base0_0037_leafM_ok ?_ base0_0037_rest
  · rw [base0_0037_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0037_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0037_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0037_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0037_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0037_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0037_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 38. A private group that is empty is not listed. -/
def base0_0038 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {0, 4}, {1, 3}, {1, 5}, {2, 4}, {3, 5}, {4, 5}],
   [8, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0038_nz : NeZero base0_0038.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0038_U : List (Fin base0_0038.n × Fin base0_0038.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (14 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (10 : Fin 15))]

theorem base0_0038_unknowns : base0_0038.unknownList = base0_0038_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0038_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 11), (.pos (.cap 1), 4), (.pos (.cap 2), 4),
    (.pos (.cap 3), 3), (.pos (.cap 4), 3), (.pos (.cap 5), 4),
    (.pos (.cap 6), 4), (.pos (.cap 9), 1), (.pos (.cap 11), 1),
    (.pos (.cap 14), 1), (.pos (.paircap 7 14), 1), (.pos (.floor {2, 4} [0, 3, 5, 12]), 2),
    (.pos (.floor {3, 5} [0, 4, 6, 13]), 2), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 2), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 10]), 2),
    (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8, 9, 12]), 4), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10, 11, 13]), 4), (.pos (.floor {0, 1, 2, 5} [0, 1, 2, 3, 6, 7, 8, 11]), 1),
    (.pos (.floor {0, 1, 3, 4} [0, 1, 2, 4, 5, 7, 9, 10]), 1), (.pos (.floor {0, 1, 4, 5} [0, 1, 2, 5, 6, 7, 9, 11, 14]), 2), (.pos (.floor {0, 3, 4, 5} [0, 1, 4, 5, 6, 9, 13, 14]), 1),
    (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 11, 12, 14]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 3), 4), (.pos (.contact 0 4), 4), (.pos (.nosilent 0 7 1 2), 3),
    (.pos (.nosilent 0 8 1 3), 4), (.pos (.pair 1 4 (none : Option (Fin 15))), 2), (.pos (.pair 1 6 (none : Option (Fin 15))), 1),
    (.pos (.pair 2 3 (none : Option (Fin 15))), 2), (.pos (.nosilent 0 10 2 4), 4), (.pos (.pair 2 5 (none : Option (Fin 15))), 1),
    (.pos (.pair 3 4 (none : Option (Fin 15))), 4), (.pos (.pair 5 6 (some 14 : Option (Fin 15))), 2), (.pos (.sees 0 4 [5, 9, 12, 14]), 4),
    (.pos (.sees 0 5 [6, 11, 13, 14]), 4), (.pos (.sees 1 3 [4, 10, 13]), 1), (.pos (.sees 1 5 [6, 11, 13, 14]), 2),
    (.pos (.sees 2 2 [3, 8, 12]), 1), (.pos (.sees 2 4 [5, 9, 12, 14]), 2), (.pos (.sees 3 3 [4, 10, 13]), 1),
    (.pos (.sees 3 5 [6, 11, 13, 14]), 2), (.pos (.sees 4 2 [3, 8, 12]), 1), (.pos (.sees 4 4 [5, 9, 12, 14]), 2),
    (.pos (.sees 5 1 [2, 7, 10, 11]), 1), (.pos (.sees 5 3 [4, 10, 13]), 2), (.pos (.sees 5 5 [6, 11, 13, 14]), 1),
    (.pos (.sees 6 0 [1, 7, 8, 9]), 1), (.pos (.sees 6 2 [3, 8, 12]), 2), (.pos (.sees 6 4 [5, 9, 12, 14]), 1),
    (.pos (.sees 14 2 [3, 8, 12]), 1), (.pos (.sees 14 3 [4, 10, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0038_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [4137], [8273], [399], [1175], [4907], [11349], [2511], [1719], [19175], [25203], [22637], [], [], [], [], [], [], [], [], [], [], [], [], [], [21024], [26688], [9232], [26688], [4360], [21024], [9232], [26688], [4360], [21024], [3204], [9232], [26688], [898], [4360], [21024], [4360], [9232]]

/-- The masks are those of the entries. -/
theorem base0_0038_leafM_ok : base0_0038_leafM = base0_0038_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0038_plainE : base0_0038.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0038_inj : Function.Injective base0_0038.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0038_ok : Leaf.okPart base0_0038 [] base0_0038_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0038_chunk0 : Leaf.unkPartM base0_0038_leaf base0_0038_leafM (List.take 32 base0_0038_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0038_chunk1 : Leaf.unkPartM base0_0038_leaf base0_0038_leafM (List.take 32 (List.drop 32 base0_0038_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0038_chunk2 : Leaf.unkPartM base0_0038_leaf base0_0038_leafM (List.take 32 (List.drop 64 base0_0038_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0038_chunk3 : Leaf.unkPartM base0_0038_leaf base0_0038_leafM (List.take 32 (List.drop 96 base0_0038_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0038_chunk4 : Leaf.unkPartM base0_0038_leaf base0_0038_leafM (List.take 32 (List.drop 128 base0_0038_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0038_rest : Leaf.restPart base0_0038 base0_0038_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0038_checked : Leaf.check base0_0038 [] base0_0038_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0038) (ok := base0_0038_leaf) (chunks := [(List.take 32 base0_0038_U), (List.take 32 (List.drop 32 base0_0038_U)), (List.take 32 (List.drop 64 base0_0038_U)), (List.take 32 (List.drop 96 base0_0038_U)), (List.take 32 (List.drop 128 base0_0038_U))]) base0_0038_ok rfl ?_ base0_0038_leafM_ok ?_ base0_0038_rest
  · rw [base0_0038_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0038_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0038_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0038_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0038_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0038_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 39. A private group that is empty is not listed. -/
def base0_0039 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {0, 4}, {1, 3}, {1, 5}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0039_nz : NeZero base0_0039.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0039_U : List (Fin base0_0039.n × Fin base0_0039.n) :=
  [((0 : Fin 17), (0 : Fin 17)), ((0 : Fin 17), (1 : Fin 17)), ((0 : Fin 17), (2 : Fin 17)), ((0 : Fin 17), (3 : Fin 17)), ((0 : Fin 17), (4 : Fin 17)), ((0 : Fin 17), (5 : Fin 17)), ((0 : Fin 17), (6 : Fin 17)), ((0 : Fin 17), (7 : Fin 17)), ((0 : Fin 17), (8 : Fin 17)), ((0 : Fin 17), (9 : Fin 17)), ((0 : Fin 17), (10 : Fin 17)), ((0 : Fin 17), (11 : Fin 17)), ((0 : Fin 17), (12 : Fin 17)), ((0 : Fin 17), (13 : Fin 17)), ((0 : Fin 17), (14 : Fin 17)), ((0 : Fin 17), (15 : Fin 17)), ((0 : Fin 17), (16 : Fin 17)), ((1 : Fin 17), (0 : Fin 17)), ((1 : Fin 17), (2 : Fin 17)), ((1 : Fin 17), (3 : Fin 17)), ((1 : Fin 17), (4 : Fin 17)), ((1 : Fin 17), (5 : Fin 17)), ((1 : Fin 17), (6 : Fin 17)), ((1 : Fin 17), (10 : Fin 17)), ((1 : Fin 17), (11 : Fin 17)), ((1 : Fin 17), (12 : Fin 17)), ((1 : Fin 17), (13 : Fin 17)), ((1 : Fin 17), (14 : Fin 17)), ((1 : Fin 17), (15 : Fin 17)), ((1 : Fin 17), (16 : Fin 17)), ((2 : Fin 17), (0 : Fin 17)), ((2 : Fin 17), (1 : Fin 17)), ((2 : Fin 17), (3 : Fin 17)), ((2 : Fin 17), (4 : Fin 17)), ((2 : Fin 17), (5 : Fin 17)), ((2 : Fin 17), (6 : Fin 17)), ((2 : Fin 17), (8 : Fin 17)), ((2 : Fin 17), (9 : Fin 17)), ((2 : Fin 17), (12 : Fin 17)), ((2 : Fin 17), (13 : Fin 17)), ((2 : Fin 17), (14 : Fin 17)), ((2 : Fin 17), (15 : Fin 17)), ((2 : Fin 17), (16 : Fin 17)), ((3 : Fin 17), (0 : Fin 17)), ((3 : Fin 17), (1 : Fin 17)), ((3 : Fin 17), (2 : Fin 17)), ((3 : Fin 17), (4 : Fin 17)), ((3 : Fin 17), (5 : Fin 17)), ((3 : Fin 17), (6 : Fin 17)), ((3 : Fin 17), (7 : Fin 17)), ((3 : Fin 17), (9 : Fin 17)), ((3 : Fin 17), (10 : Fin 17)), ((3 : Fin 17), (11 : Fin 17)), ((3 : Fin 17), (14 : Fin 17)), ((3 : Fin 17), (15 : Fin 17)), ((3 : Fin 17), (16 : Fin 17)), ((4 : Fin 17), (0 : Fin 17)), ((4 : Fin 17), (1 : Fin 17)), ((4 : Fin 17), (2 : Fin 17)), ((4 : Fin 17), (3 : Fin 17)), ((4 : Fin 17), (5 : Fin 17)), ((4 : Fin 17), (6 : Fin 17)), ((4 : Fin 17), (7 : Fin 17)), ((4 : Fin 17), (8 : Fin 17)), ((4 : Fin 17), (9 : Fin 17)), ((4 : Fin 17), (11 : Fin 17)), ((4 : Fin 17), (12 : Fin 17)), ((4 : Fin 17), (13 : Fin 17)), ((4 : Fin 17), (16 : Fin 17)), ((5 : Fin 17), (0 : Fin 17)), ((5 : Fin 17), (1 : Fin 17)), ((5 : Fin 17), (2 : Fin 17)), ((5 : Fin 17), (3 : Fin 17)), ((5 : Fin 17), (4 : Fin 17)), ((5 : Fin 17), (6 : Fin 17)), ((5 : Fin 17), (7 : Fin 17)), ((5 : Fin 17), (8 : Fin 17)), ((5 : Fin 17), (10 : Fin 17)), ((5 : Fin 17), (11 : Fin 17)), ((5 : Fin 17), (13 : Fin 17)), ((5 : Fin 17), (15 : Fin 17)), ((6 : Fin 17), (0 : Fin 17)), ((6 : Fin 17), (1 : Fin 17)), ((6 : Fin 17), (2 : Fin 17)), ((6 : Fin 17), (3 : Fin 17)), ((6 : Fin 17), (4 : Fin 17)), ((6 : Fin 17), (5 : Fin 17)), ((6 : Fin 17), (7 : Fin 17)), ((6 : Fin 17), (8 : Fin 17)), ((6 : Fin 17), (9 : Fin 17)), ((6 : Fin 17), (10 : Fin 17)), ((6 : Fin 17), (12 : Fin 17)), ((6 : Fin 17), (14 : Fin 17)), ((7 : Fin 17), (0 : Fin 17)), ((7 : Fin 17), (3 : Fin 17)), ((7 : Fin 17), (4 : Fin 17)), ((7 : Fin 17), (5 : Fin 17)), ((7 : Fin 17), (6 : Fin 17)), ((7 : Fin 17), (12 : Fin 17)), ((7 : Fin 17), (13 : Fin 17)), ((7 : Fin 17), (14 : Fin 17)), ((7 : Fin 17), (15 : Fin 17)), ((7 : Fin 17), (16 : Fin 17)), ((8 : Fin 17), (0 : Fin 17)), ((8 : Fin 17), (2 : Fin 17)), ((8 : Fin 17), (4 : Fin 17)), ((8 : Fin 17), (5 : Fin 17)), ((8 : Fin 17), (6 : Fin 17)), ((8 : Fin 17), (10 : Fin 17)), ((8 : Fin 17), (11 : Fin 17)), ((8 : Fin 17), (14 : Fin 17)), ((8 : Fin 17), (15 : Fin 17)), ((8 : Fin 17), (16 : Fin 17)), ((9 : Fin 17), (0 : Fin 17)), ((9 : Fin 17), (2 : Fin 17)), ((9 : Fin 17), (3 : Fin 17)), ((9 : Fin 17), (4 : Fin 17)), ((9 : Fin 17), (6 : Fin 17)), ((9 : Fin 17), (10 : Fin 17)), ((9 : Fin 17), (11 : Fin 17)), ((9 : Fin 17), (13 : Fin 17)), ((9 : Fin 17), (15 : Fin 17)), ((10 : Fin 17), (0 : Fin 17)), ((10 : Fin 17), (1 : Fin 17)), ((10 : Fin 17), (3 : Fin 17)), ((10 : Fin 17), (5 : Fin 17)), ((10 : Fin 17), (6 : Fin 17)), ((10 : Fin 17), (8 : Fin 17)), ((10 : Fin 17), (9 : Fin 17)), ((10 : Fin 17), (12 : Fin 17)), ((10 : Fin 17), (13 : Fin 17)), ((10 : Fin 17), (16 : Fin 17)), ((11 : Fin 17), (0 : Fin 17)), ((11 : Fin 17), (1 : Fin 17)), ((11 : Fin 17), (3 : Fin 17)), ((11 : Fin 17), (4 : Fin 17)), ((11 : Fin 17), (5 : Fin 17)), ((11 : Fin 17), (8 : Fin 17)), ((11 : Fin 17), (9 : Fin 17)), ((11 : Fin 17), (12 : Fin 17)), ((11 : Fin 17), (14 : Fin 17)), ((12 : Fin 17), (0 : Fin 17)), ((12 : Fin 17), (1 : Fin 17)), ((12 : Fin 17), (2 : Fin 17)), ((12 : Fin 17), (4 : Fin 17)), ((12 : Fin 17), (6 : Fin 17)), ((12 : Fin 17), (7 : Fin 17)), ((12 : Fin 17), (10 : Fin 17)), ((12 : Fin 17), (11 : Fin 17)), ((12 : Fin 17), (15 : Fin 17)), ((13 : Fin 17), (0 : Fin 17)), ((13 : Fin 17), (1 : Fin 17)), ((13 : Fin 17), (2 : Fin 17)), ((13 : Fin 17), (4 : Fin 17)), ((13 : Fin 17), (5 : Fin 17)), ((13 : Fin 17), (7 : Fin 17)), ((13 : Fin 17), (9 : Fin 17)), ((13 : Fin 17), (10 : Fin 17)), ((13 : Fin 17), (14 : Fin 17)), ((14 : Fin 17), (0 : Fin 17)), ((14 : Fin 17), (1 : Fin 17)), ((14 : Fin 17), (2 : Fin 17)), ((14 : Fin 17), (3 : Fin 17)), ((14 : Fin 17), (6 : Fin 17)), ((14 : Fin 17), (7 : Fin 17)), ((14 : Fin 17), (8 : Fin 17)), ((14 : Fin 17), (11 : Fin 17)), ((14 : Fin 17), (13 : Fin 17)), ((15 : Fin 17), (0 : Fin 17)), ((15 : Fin 17), (1 : Fin 17)), ((15 : Fin 17), (2 : Fin 17)), ((15 : Fin 17), (3 : Fin 17)), ((15 : Fin 17), (5 : Fin 17)), ((15 : Fin 17), (7 : Fin 17)), ((15 : Fin 17), (8 : Fin 17)), ((15 : Fin 17), (9 : Fin 17)), ((15 : Fin 17), (12 : Fin 17)), ((16 : Fin 17), (0 : Fin 17)), ((16 : Fin 17), (1 : Fin 17)), ((16 : Fin 17), (2 : Fin 17)), ((16 : Fin 17), (3 : Fin 17)), ((16 : Fin 17), (4 : Fin 17)), ((16 : Fin 17), (7 : Fin 17)), ((16 : Fin 17), (8 : Fin 17)), ((16 : Fin 17), (10 : Fin 17))]

theorem base0_0039_unknowns : base0_0039.unknownList = base0_0039_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0039_leaf : List (Row 17 × ℤ) :=
  [
    (.pos (.cap 0), 14), (.pos (.cap 1), 4), (.pos (.cap 2), 4),
    (.pos (.cap 3), 4), (.pos (.cap 4), 4), (.pos (.cap 5), 4),
    (.pos (.cap 6), 4), (.pos (.paircap 8 10), 4), (.pos (.paircap 12 15), 4),
    (.pos (.paircap 13 14), 4), (.pos (.floor {0, 1} [0, 1, 2, 7]), 4), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8, 9, 12]), 4),
    (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 9, 14]), 4), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 11, 13]), 4), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10, 11, 15]), 4),
    (.pos (.floor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8, 10]), 4), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 12, 13, 14, 15, 16]), 4), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1), (.pos (.contact 0 4), 1),
    (.pos (.contact 0 5), 1), (.pos (.contact 0 6), 1), (.pos (.nosilent 0 7 1 2), 4),
    (.pos (.nosilent 0 8 1 3), 4), (.pos (.nosilent 0 10 2 4), 4), (.pos (.pair 5 6 (some 16 : Option (Fin 17))), 4),
    (.pos (.sees 0 0 [1, 7, 8, 9]), 1), (.pos (.sees 0 1 [2, 7, 10, 11]), 1), (.pos (.sees 0 2 [3, 8, 12, 13]), 1),
    (.pos (.sees 0 3 [4, 10, 14, 15]), 1), (.pos (.sees 0 4 [5, 9, 12, 14, 16]), 5), (.pos (.sees 0 5 [6, 11, 13, 15, 16]), 5),
    (.pos (.sees 1 5 [6, 11, 13, 15, 16]), 4), (.pos (.sees 2 4 [5, 9, 12, 14, 16]), 4), (.pos (.sees 5 1 [2, 7, 10, 11]), 4),
    (.pos (.sees 6 0 [1, 7, 8, 9]), 4)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0039_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [135], [4907], [16947], [10317], [35925], [1439], [127097], [], [], [], [], [], [], [], [], [], [], [898], [3204], [12552], [50192], [86560], [108608], [108608], [86560], [3204], [898]]

/-- The masks are those of the entries. -/
theorem base0_0039_leafM_ok : base0_0039_leafM = base0_0039_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0039_plainE : base0_0039.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0039_inj : Function.Injective base0_0039.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0039_ok : Leaf.okPart base0_0039 [] base0_0039_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0039_chunk0 : Leaf.unkPartM base0_0039_leaf base0_0039_leafM (List.take 32 base0_0039_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0039_chunk1 : Leaf.unkPartM base0_0039_leaf base0_0039_leafM (List.take 32 (List.drop 32 base0_0039_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0039_chunk2 : Leaf.unkPartM base0_0039_leaf base0_0039_leafM (List.take 32 (List.drop 64 base0_0039_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0039_chunk3 : Leaf.unkPartM base0_0039_leaf base0_0039_leafM (List.take 32 (List.drop 96 base0_0039_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0039_chunk4 : Leaf.unkPartM base0_0039_leaf base0_0039_leafM (List.take 32 (List.drop 128 base0_0039_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0039_chunk5 : Leaf.unkPartM base0_0039_leaf base0_0039_leafM (List.take 32 (List.drop 160 base0_0039_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0039_rest : Leaf.restPart base0_0039 base0_0039_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0039_checked : Leaf.check base0_0039 [] base0_0039_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0039) (ok := base0_0039_leaf) (chunks := [(List.take 32 base0_0039_U), (List.take 32 (List.drop 32 base0_0039_U)), (List.take 32 (List.drop 64 base0_0039_U)), (List.take 32 (List.drop 96 base0_0039_U)), (List.take 32 (List.drop 128 base0_0039_U)), (List.take 32 (List.drop 160 base0_0039_U))]) base0_0039_ok rfl ?_ base0_0039_leafM_ok ?_ base0_0039_rest
  · rw [base0_0039_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0039_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0039_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0039_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0039_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0039_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0039_chunk5

end Erdos151
