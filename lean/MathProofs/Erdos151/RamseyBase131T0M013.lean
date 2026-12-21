import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 260 to 279 of the count triple (8, 16, 36) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 260. A private group that is empty is not listed. -/
def base0_0260 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 2}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 2, 3, 3, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0260_nz : NeZero base0_0260.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0260_U : List (Fin base0_0260.n × Fin base0_0260.n) :=
  [((0 : Fin 11), (0 : Fin 11)), ((0 : Fin 11), (1 : Fin 11)), ((0 : Fin 11), (2 : Fin 11)), ((0 : Fin 11), (3 : Fin 11)), ((0 : Fin 11), (4 : Fin 11)), ((0 : Fin 11), (5 : Fin 11)), ((0 : Fin 11), (6 : Fin 11)), ((0 : Fin 11), (7 : Fin 11)), ((0 : Fin 11), (8 : Fin 11)), ((0 : Fin 11), (9 : Fin 11)), ((0 : Fin 11), (10 : Fin 11)), ((1 : Fin 11), (0 : Fin 11)), ((1 : Fin 11), (2 : Fin 11)), ((1 : Fin 11), (3 : Fin 11)), ((1 : Fin 11), (4 : Fin 11)), ((1 : Fin 11), (5 : Fin 11)), ((1 : Fin 11), (6 : Fin 11)), ((1 : Fin 11), (8 : Fin 11)), ((1 : Fin 11), (9 : Fin 11)), ((1 : Fin 11), (10 : Fin 11)), ((2 : Fin 11), (0 : Fin 11)), ((2 : Fin 11), (1 : Fin 11)), ((2 : Fin 11), (3 : Fin 11)), ((2 : Fin 11), (4 : Fin 11)), ((2 : Fin 11), (5 : Fin 11)), ((2 : Fin 11), (6 : Fin 11)), ((2 : Fin 11), (7 : Fin 11)), ((2 : Fin 11), (9 : Fin 11)), ((2 : Fin 11), (10 : Fin 11)), ((3 : Fin 11), (0 : Fin 11)), ((3 : Fin 11), (1 : Fin 11)), ((3 : Fin 11), (2 : Fin 11)), ((3 : Fin 11), (4 : Fin 11)), ((3 : Fin 11), (5 : Fin 11)), ((3 : Fin 11), (6 : Fin 11)), ((3 : Fin 11), (7 : Fin 11)), ((3 : Fin 11), (9 : Fin 11)), ((3 : Fin 11), (10 : Fin 11)), ((4 : Fin 11), (0 : Fin 11)), ((4 : Fin 11), (1 : Fin 11)), ((4 : Fin 11), (2 : Fin 11)), ((4 : Fin 11), (3 : Fin 11)), ((4 : Fin 11), (5 : Fin 11)), ((4 : Fin 11), (6 : Fin 11)), ((4 : Fin 11), (7 : Fin 11)), ((4 : Fin 11), (8 : Fin 11)), ((4 : Fin 11), (10 : Fin 11)), ((5 : Fin 11), (0 : Fin 11)), ((5 : Fin 11), (1 : Fin 11)), ((5 : Fin 11), (2 : Fin 11)), ((5 : Fin 11), (3 : Fin 11)), ((5 : Fin 11), (4 : Fin 11)), ((5 : Fin 11), (6 : Fin 11)), ((5 : Fin 11), (8 : Fin 11)), ((5 : Fin 11), (9 : Fin 11)), ((6 : Fin 11), (0 : Fin 11)), ((6 : Fin 11), (1 : Fin 11)), ((6 : Fin 11), (2 : Fin 11)), ((6 : Fin 11), (3 : Fin 11)), ((6 : Fin 11), (4 : Fin 11)), ((6 : Fin 11), (5 : Fin 11)), ((6 : Fin 11), (7 : Fin 11)), ((6 : Fin 11), (8 : Fin 11)), ((7 : Fin 11), (0 : Fin 11)), ((7 : Fin 11), (2 : Fin 11)), ((7 : Fin 11), (3 : Fin 11)), ((7 : Fin 11), (4 : Fin 11)), ((7 : Fin 11), (6 : Fin 11)), ((7 : Fin 11), (8 : Fin 11)), ((7 : Fin 11), (9 : Fin 11)), ((8 : Fin 11), (0 : Fin 11)), ((8 : Fin 11), (1 : Fin 11)), ((8 : Fin 11), (4 : Fin 11)), ((8 : Fin 11), (5 : Fin 11)), ((8 : Fin 11), (6 : Fin 11)), ((8 : Fin 11), (7 : Fin 11)), ((8 : Fin 11), (9 : Fin 11)), ((8 : Fin 11), (10 : Fin 11)), ((9 : Fin 11), (0 : Fin 11)), ((9 : Fin 11), (1 : Fin 11)), ((9 : Fin 11), (2 : Fin 11)), ((9 : Fin 11), (3 : Fin 11)), ((9 : Fin 11), (5 : Fin 11)), ((9 : Fin 11), (7 : Fin 11)), ((9 : Fin 11), (8 : Fin 11)), ((10 : Fin 11), (0 : Fin 11)), ((10 : Fin 11), (1 : Fin 11)), ((10 : Fin 11), (2 : Fin 11)), ((10 : Fin 11), (3 : Fin 11)), ((10 : Fin 11), (4 : Fin 11)), ((10 : Fin 11), (8 : Fin 11))]

theorem base0_0260_unknowns : base0_0260.unknownList = base0_0260_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0260_leaf : List (Row 11 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 2 3), 1), (.pos (.paircap 4 6), 1),
    (.pos (.impossibleFloor {0, 4} [0, 1, 5, 7]), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3, 8]), 1), (.pos (.innerFloor {1, 2} [0, 2, 3, 8]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 9]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 8]), 1), (.pos (.contact 0 1), 1),
    (.pos (.sees 0 4 [5, 7, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0260_leafM : List (List ℕ) :=
  [[], [], [], [], [], [269], [593], [], [], [1184]]

/-- The masks are those of the entries. -/
theorem base0_0260_leafM_ok : base0_0260_leafM = base0_0260_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0260_plainE : base0_0260.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0260_inj : Function.Injective base0_0260.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0260_ok : Leaf.okPart base0_0260 [] base0_0260_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0260_chunk0 : Leaf.unkPartM base0_0260_leaf base0_0260_leafM (List.take 32 base0_0260_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0260_chunk1 : Leaf.unkPartM base0_0260_leaf base0_0260_leafM (List.take 32 (List.drop 32 base0_0260_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0260_chunk2 : Leaf.unkPartM base0_0260_leaf base0_0260_leafM (List.take 32 (List.drop 64 base0_0260_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0260_rest : Leaf.restPart base0_0260 base0_0260_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0260_checked : Leaf.check base0_0260 [] base0_0260_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0260) (ok := base0_0260_leaf) (chunks := [(List.take 32 base0_0260_U), (List.take 32 (List.drop 32 base0_0260_U)), (List.take 32 (List.drop 64 base0_0260_U))]) base0_0260_ok rfl ?_ base0_0260_leafM_ok ?_ base0_0260_rest
  · rw [base0_0260_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0260_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0260_chunk1
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0260_chunk2

/-- The labels, the sizes of their classes and the ordered edge total of
representative 261. A private group that is empty is not listed. -/
def base0_0261 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 2}, {1, 3}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 2, 2, 1, 1, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0261_nz : NeZero base0_0261.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0261_U : List (Fin base0_0261.n × Fin base0_0261.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base0_0261_unknowns : base0_0261.unknownList = base0_0261_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0261_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 3), 2), (.pos (.cap 4), 2),
    (.pos (.cap 5), 2), (.pos (.impossibleFloor {0, 4} [0, 1, 5, 7]), 3), (.pos (.impossibleFloor {1, 2} [0, 2, 3, 8]), 3),
    (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9]), 2),
    (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 10, 11, 12]), 2), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 5), 1), (.pos (.nosilent 0 8 2 3), 1),
    (.pos (.nosilent 0 9 2 4), 1), (.pos (.pair 3 5 (none : Option (Fin 13))), 1), (.pos (.sees 0 5 [6, 10, 11, 12]), 1),
    (.pos (.sees 3 0 [1, 7]), 1), (.pos (.sees 4 0 [1, 7]), 1), (.pos (.sees 5 1 [2, 8, 9]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0261_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [171], [179], [797], [7289], [], [], [], [], [], [], [], [7232], [130], [130], [772]]

/-- The masks are those of the entries. -/
theorem base0_0261_leafM_ok : base0_0261_leafM = base0_0261_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0261_plainE : base0_0261.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0261_inj : Function.Injective base0_0261.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0261_ok : Leaf.okPart base0_0261 [] base0_0261_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0261_chunk0 : Leaf.unkPartM base0_0261_leaf base0_0261_leafM (List.take 32 base0_0261_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0261_chunk1 : Leaf.unkPartM base0_0261_leaf base0_0261_leafM (List.take 32 (List.drop 32 base0_0261_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0261_chunk2 : Leaf.unkPartM base0_0261_leaf base0_0261_leafM (List.take 32 (List.drop 64 base0_0261_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0261_chunk3 : Leaf.unkPartM base0_0261_leaf base0_0261_leafM (List.take 32 (List.drop 96 base0_0261_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0261_rest : Leaf.restPart base0_0261 base0_0261_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0261_checked : Leaf.check base0_0261 [] base0_0261_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0261) (ok := base0_0261_leaf) (chunks := [(List.take 32 base0_0261_U), (List.take 32 (List.drop 32 base0_0261_U)), (List.take 32 (List.drop 64 base0_0261_U)), (List.take 32 (List.drop 96 base0_0261_U))]) base0_0261_ok rfl ?_ base0_0261_leafM_ok ?_ base0_0261_rest
  · rw [base0_0261_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0261_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0261_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0261_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0261_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 262. A private group that is empty is not listed. -/
def base0_0262 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 2}, {1, 4}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 2, 2, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0262_nz : NeZero base0_0262.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0262_U : List (Fin base0_0262.n × Fin base0_0262.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base0_0262_unknowns : base0_0262.unknownList = base0_0262_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0262_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.paircap 4 6), 1), (.pos (.impossibleFloor {0, 4} [0, 1, 5, 7]), 2), (.pos (.impossibleFloor {1, 2} [0, 2, 3, 8]), 2),
    (.pos (.floor {1, 3} [0, 2, 4]), 1), (.pos (.floor {3, 5} [0, 4, 6, 11]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 8]), 1),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9]), 1), (.pos (.contact 0 1), 1), (.pos (.pair 1 4 (none : Option (Fin 13))), 1),
    (.pos (.sees 0 2 [3, 8, 10]), 1), (.pos (.sees 0 4 [5, 7, 9, 12]), 1), (.pos (.sees 0 5 [6, 10, 11, 12]), 1),
    (.pos (.sees 1 5 [6, 10, 11, 12]), 1), (.pos (.sees 2 5 [6, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0262_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [21], [2129], [271], [679], [], [], [1288], [4768], [7232], [7232], [7232]]

/-- The masks are those of the entries. -/
theorem base0_0262_leafM_ok : base0_0262_leafM = base0_0262_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0262_plainE : base0_0262.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0262_inj : Function.Injective base0_0262.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0262_ok : Leaf.okPart base0_0262 [] base0_0262_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0262_chunk0 : Leaf.unkPartM base0_0262_leaf base0_0262_leafM (List.take 32 base0_0262_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0262_chunk1 : Leaf.unkPartM base0_0262_leaf base0_0262_leafM (List.take 32 (List.drop 32 base0_0262_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0262_chunk2 : Leaf.unkPartM base0_0262_leaf base0_0262_leafM (List.take 32 (List.drop 64 base0_0262_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0262_chunk3 : Leaf.unkPartM base0_0262_leaf base0_0262_leafM (List.take 32 (List.drop 96 base0_0262_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0262_rest : Leaf.restPart base0_0262 base0_0262_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0262_checked : Leaf.check base0_0262 [] base0_0262_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0262) (ok := base0_0262_leaf) (chunks := [(List.take 32 base0_0262_U), (List.take 32 (List.drop 32 base0_0262_U)), (List.take 32 (List.drop 64 base0_0262_U)), (List.take 32 (List.drop 96 base0_0262_U))]) base0_0262_ok rfl ?_ base0_0262_leafM_ok ?_ base0_0262_rest
  · rw [base0_0262_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0262_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0262_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0262_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0262_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 263. A private group that is empty is not listed. -/
def base0_0263 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 2}, {1, 5}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 2, 2, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0263_nz : NeZero base0_0263.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0263_U : List (Fin base0_0263.n × Fin base0_0263.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base0_0263_unknowns : base0_0263.unknownList = base0_0263_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0263_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 7), (.pos (.cap 1), 2), (.pos (.cap 2), 2),
    (.pos (.cap 3), 2), (.pos (.cap 4), 2), (.pos (.cap 5), 2),
    (.pos (.cap 6), 2), (.pos (.paircap 2 3), 2), (.pos (.paircap 9 11), 1),
    (.pos (.paircap 10 11), 1), (.pos (.impossibleFloor {0, 4} [0, 1, 5, 7]), 7), (.pos (.impossibleFloor {1, 2} [0, 2, 3, 8]), 7),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 8]), 2), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7]), 1),
    (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 11]), 2), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8]), 2), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8, 9, 10]), 2),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 12]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 12]), 1), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 11, 12, 13]), 1),
    (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 10, 11, 12, 13]), 1), (.pos (.contact 0 1), 3), (.pos (.contact 0 4), 1),
    (.pos (.contact 0 5), 1), (.pos (.pair 1 2 (none : Option (Fin 14))), 1), (.pos (.pair 1 3 (none : Option (Fin 14))), 1),
    (.pos (.pair 1 4 (none : Option (Fin 14))), 2), (.pos (.nosilent 0 7 1 5), 1), (.pos (.nosilent 0 8 2 3), 1),
    (.pos (.sees 0 4 [5, 7, 11, 13]), 2), (.pos (.sees 0 5 [6, 9, 10, 12, 13]), 3), (.pos (.sees 1 5 [6, 9, 10, 12, 13]), 2),
    (.pos (.sees 2 4 [5, 7, 11, 13]), 1), (.pos (.sees 3 4 [5, 7, 11, 13]), 1), (.pos (.sees 5 1 [2, 8, 9]), 1),
    (.pos (.sees 5 2 [3, 8, 10]), 1), (.pos (.sees 6 0 [1, 7]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0263_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [271], [167], [171], [2227], [285], [1869], [4693], [5209], [14965], [15481], [], [], [], [], [], [], [], [], [10400], [13888], [13888], [10400], [10400], [772], [1288], [130]]

/-- The masks are those of the entries. -/
theorem base0_0263_leafM_ok : base0_0263_leafM = base0_0263_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0263_plainE : base0_0263.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0263_inj : Function.Injective base0_0263.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0263_ok : Leaf.okPart base0_0263 [] base0_0263_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0263_chunk0 : Leaf.unkPartM base0_0263_leaf base0_0263_leafM (List.take 32 base0_0263_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0263_chunk1 : Leaf.unkPartM base0_0263_leaf base0_0263_leafM (List.take 32 (List.drop 32 base0_0263_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0263_chunk2 : Leaf.unkPartM base0_0263_leaf base0_0263_leafM (List.take 32 (List.drop 64 base0_0263_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0263_chunk3 : Leaf.unkPartM base0_0263_leaf base0_0263_leafM (List.take 32 (List.drop 96 base0_0263_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0263_chunk4 : Leaf.unkPartM base0_0263_leaf base0_0263_leafM (List.take 32 (List.drop 128 base0_0263_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0263_rest : Leaf.restPart base0_0263 base0_0263_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0263_checked : Leaf.check base0_0263 [] base0_0263_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0263) (ok := base0_0263_leaf) (chunks := [(List.take 32 base0_0263_U), (List.take 32 (List.drop 32 base0_0263_U)), (List.take 32 (List.drop 64 base0_0263_U)), (List.take 32 (List.drop 96 base0_0263_U)), (List.take 32 (List.drop 128 base0_0263_U))]) base0_0263_ok rfl ?_ base0_0263_leafM_ok ?_ base0_0263_rest
  · rw [base0_0263_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0263_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0263_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0263_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0263_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0263_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 264. A private group that is empty is not listed. -/
def base0_0264 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 2, 1, 1, 1, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0264_nz : NeZero base0_0264.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0264_U : List (Fin base0_0264.n × Fin base0_0264.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base0_0264_unknowns : base0_0264.unknownList = base0_0264_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0264_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 2), (.pos (.cap 2), 2),
    (.pos (.cap 6), 1), (.pos (.impossibleFloor {0, 4} [0, 1, 5, 7]), 4), (.pos (.floor {1, 2} [0, 2, 3, 8]), 2),
    (.pos (.floor {1, 3} [0, 2, 4, 9]), 2), (.pos (.floor {2, 5} [0, 3, 6, 11]), 1), (.pos (.floor {3, 5} [0, 4, 6, 12]), 1),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 10]), 2), (.pos (.contact 0 1), 4), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 4), 1), (.pos (.contact 0 5), 1), (.pos (.pair 1 2 (none : Option (Fin 14))), 2),
    (.pos (.nosilent 0 7 1 5), 1), (.pos (.nosilent 0 8 2 3), 2), (.pos (.nosilent 0 9 2 4), 2),
    (.pos (.sees 0 4 [5, 7, 10, 13]), 1), (.pos (.sees 0 5 [6, 11, 12, 13]), 3), (.pos (.sees 1 2 [3, 8, 11]), 2),
    (.pos (.sees 1 3 [4, 9, 12]), 2), (.pos (.sees 2 5 [6, 11, 12, 13]), 2), (.pos (.sees 6 0 [1, 7]), 1),
    (.pos (.sees 6 1 [2, 8, 9, 10]), 1), (.pos (.sees 13 0 [1, 7]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0264_leafM : List (List ℕ) :=
  [[], [], [], [], [], [269], [533], [2121], [4177], [1191], [], [], [], [], [], [], [], [], [9376], [14400], [2312], [4624], [14400], [130], [1796], [130]]

/-- The masks are those of the entries. -/
theorem base0_0264_leafM_ok : base0_0264_leafM = base0_0264_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0264_plainE : base0_0264.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0264_inj : Function.Injective base0_0264.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0264_ok : Leaf.okPart base0_0264 [] base0_0264_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0264_chunk0 : Leaf.unkPartM base0_0264_leaf base0_0264_leafM (List.take 32 base0_0264_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0264_chunk1 : Leaf.unkPartM base0_0264_leaf base0_0264_leafM (List.take 32 (List.drop 32 base0_0264_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0264_chunk2 : Leaf.unkPartM base0_0264_leaf base0_0264_leafM (List.take 32 (List.drop 64 base0_0264_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0264_chunk3 : Leaf.unkPartM base0_0264_leaf base0_0264_leafM (List.take 32 (List.drop 96 base0_0264_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0264_chunk4 : Leaf.unkPartM base0_0264_leaf base0_0264_leafM (List.take 32 (List.drop 128 base0_0264_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0264_rest : Leaf.restPart base0_0264 base0_0264_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0264_checked : Leaf.check base0_0264 [] base0_0264_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0264) (ok := base0_0264_leaf) (chunks := [(List.take 32 base0_0264_U), (List.take 32 (List.drop 32 base0_0264_U)), (List.take 32 (List.drop 64 base0_0264_U)), (List.take 32 (List.drop 96 base0_0264_U)), (List.take 32 (List.drop 128 base0_0264_U))]) base0_0264_ok rfl ?_ base0_0264_leafM_ok ?_ base0_0264_rest
  · rw [base0_0264_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0264_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0264_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0264_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0264_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0264_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 265. A private group that is empty is not listed. -/
def base0_0265 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 2}, {1, 3}, {1, 5}, {2, 3}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 2, 1, 1, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0265_nz : NeZero base0_0265.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0265_U : List (Fin base0_0265.n × Fin base0_0265.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (8 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (7 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base0_0265_unknowns : base0_0265.unknownList = base0_0265_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0265_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.impossibleFloor {0, 4} [0, 1, 5, 7]), 2), (.pos (.floor {1, 2} [0, 2, 3, 8]), 1),
    (.pos (.floor {1, 3} [0, 2, 4, 9]), 1), (.pos (.floor {2, 3} [0, 3, 4, 11]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9, 11]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 5), 2), (.pos (.nosilent 0 7 1 5), 2),
    (.pos (.pair 2 5 (none : Option (Fin 15))), 1), (.pos (.pair 4 5 (none : Option (Fin 15))), 1), (.pos (.sees 0 5 [6, 10, 12, 13, 14]), 2),
    (.pos (.sees 2 0 [1, 7]), 1), (.pos (.sees 2 5 [6, 10, 12, 13, 14]), 1), (.pos (.sees 3 0 [1, 7]), 1),
    (.pos (.sees 3 5 [6, 10, 12, 13, 14]), 1), (.pos (.sees 4 0 [1, 7]), 1), (.pos (.sees 4 5 [6, 10, 12, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0265_leafM : List (List ℕ) :=
  [[], [], [], [], [], [269], [533], [2073], [2845], [], [], [], [], [], [29760], [130], [29760], [130], [29760], [130], [29760]]

/-- The masks are those of the entries. -/
theorem base0_0265_leafM_ok : base0_0265_leafM = base0_0265_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0265_plainE : base0_0265.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0265_inj : Function.Injective base0_0265.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0265_ok : Leaf.okPart base0_0265 [] base0_0265_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0265_chunk0 : Leaf.unkPartM base0_0265_leaf base0_0265_leafM (List.take 32 base0_0265_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0265_chunk1 : Leaf.unkPartM base0_0265_leaf base0_0265_leafM (List.take 32 (List.drop 32 base0_0265_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0265_chunk2 : Leaf.unkPartM base0_0265_leaf base0_0265_leafM (List.take 32 (List.drop 64 base0_0265_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0265_chunk3 : Leaf.unkPartM base0_0265_leaf base0_0265_leafM (List.take 32 (List.drop 96 base0_0265_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0265_chunk4 : Leaf.unkPartM base0_0265_leaf base0_0265_leafM (List.take 32 (List.drop 128 base0_0265_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0265_rest : Leaf.restPart base0_0265 base0_0265_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0265_checked : Leaf.check base0_0265 [] base0_0265_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0265) (ok := base0_0265_leaf) (chunks := [(List.take 32 base0_0265_U), (List.take 32 (List.drop 32 base0_0265_U)), (List.take 32 (List.drop 64 base0_0265_U)), (List.take 32 (List.drop 96 base0_0265_U)), (List.take 32 (List.drop 128 base0_0265_U))]) base0_0265_ok rfl ?_ base0_0265_leafM_ok ?_ base0_0265_rest
  · rw [base0_0265_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0265_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0265_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0265_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0265_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0265_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 266. A private group that is empty is not listed. -/
def base0_0266 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 2}, {1, 3}, {1, 5}, {2, 4}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 2, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0266_nz : NeZero base0_0266.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0266_U : List (Fin base0_0266.n × Fin base0_0266.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (8 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (7 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base0_0266_unknowns : base0_0266.unknownList = base0_0266_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0266_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 2), (.pos (.cap 6), 1),
    (.pos (.cap 11), 1), (.pos (.cap 14), 1), (.pos (.impossibleFloor {0, 4} [0, 1, 5, 7]), 3),
    (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7, 11]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9]), 1),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 10, 13]), 1), (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 8, 10, 11, 12, 14]), 1), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12, 13, 14]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.pair 1 2 (none : Option (Fin 15))), 1),
    (.pos (.nosilent 0 8 2 3), 1), (.pos (.nosilent 0 9 2 4), 1), (.pos (.sees 0 4 [5, 7, 11, 14]), 1),
    (.pos (.sees 0 5 [6, 10, 12, 13, 14]), 1), (.pos (.sees 2 4 [5, 7, 11, 14]), 1), (.pos (.sees 5 1 [2, 8, 9, 10]), 1),
    (.pos (.sees 5 3 [4, 9, 13]), 1), (.pos (.sees 6 0 [1, 7]), 1), (.pos (.sees 14 0 [1, 7]), 1),
    (.pos (.sees 14 3 [4, 9, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0266_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [2219], [179], [797], [9813], [23917], [30841], [], [], [], [], [], [18592], [29760], [18592], [1796], [8720], [130], [130], [8720]]

/-- The masks are those of the entries. -/
theorem base0_0266_leafM_ok : base0_0266_leafM = base0_0266_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0266_plainE : base0_0266.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0266_inj : Function.Injective base0_0266.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0266_ok : Leaf.okPart base0_0266 [] base0_0266_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0266_chunk0 : Leaf.unkPartM base0_0266_leaf base0_0266_leafM (List.take 32 base0_0266_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0266_chunk1 : Leaf.unkPartM base0_0266_leaf base0_0266_leafM (List.take 32 (List.drop 32 base0_0266_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0266_chunk2 : Leaf.unkPartM base0_0266_leaf base0_0266_leafM (List.take 32 (List.drop 64 base0_0266_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0266_chunk3 : Leaf.unkPartM base0_0266_leaf base0_0266_leafM (List.take 32 (List.drop 96 base0_0266_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0266_chunk4 : Leaf.unkPartM base0_0266_leaf base0_0266_leafM (List.take 32 (List.drop 128 base0_0266_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0266_rest : Leaf.restPart base0_0266 base0_0266_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0266_checked : Leaf.check base0_0266 [] base0_0266_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0266) (ok := base0_0266_leaf) (chunks := [(List.take 32 base0_0266_U), (List.take 32 (List.drop 32 base0_0266_U)), (List.take 32 (List.drop 64 base0_0266_U)), (List.take 32 (List.drop 96 base0_0266_U)), (List.take 32 (List.drop 128 base0_0266_U))]) base0_0266_ok rfl ?_ base0_0266_leafM_ok ?_ base0_0266_rest
  · rw [base0_0266_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0266_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0266_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0266_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0266_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0266_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 267. A private group that is empty is not listed. -/
def base0_0267 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 2}, {1, 4}, {2, 5}, {3, 5}],
   [8, 4, 3, 3, 3, 2, 1, 2, 1, 2, 2, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0267_nz : NeZero base0_0267.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0267_U : List (Fin base0_0267.n × Fin base0_0267.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (11 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((9 : Fin 12), (11 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (5 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (2 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (7 : Fin 12)), ((11 : Fin 12), (8 : Fin 12)), ((11 : Fin 12), (9 : Fin 12))]

theorem base0_0267_unknowns : base0_0267.unknownList = base0_0267_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0267_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.impossibleFloor {0, 4} [0, 1, 5, 7]), 1),
    (.pos (.floor {2, 5} [0, 3, 6, 10]), 1), (.pos (.floor {3, 5} [0, 4, 6, 11]), 1), (.pos (.impossibleFloor {0, 1, 4} [0, 1, 2, 5, 7, 9]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 8 2 3), 1),
    (.pos (.sees 0 4 [5, 7, 9]), 1), (.pos (.sees 6 0 [1, 7]), 1), (.pos (.sees 6 1 [2, 8, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0267_leafM : List (List ℕ) :=
  [[], [], [], [1097], [2129], [], [], [], [], [672], [130], [772]]

/-- The masks are those of the entries. -/
theorem base0_0267_leafM_ok : base0_0267_leafM = base0_0267_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0267_plainE : base0_0267.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0267_inj : Function.Injective base0_0267.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0267_ok : Leaf.okPart base0_0267 [] base0_0267_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0267_chunk0 : Leaf.unkPartM base0_0267_leaf base0_0267_leafM (List.take 32 base0_0267_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0267_chunk1 : Leaf.unkPartM base0_0267_leaf base0_0267_leafM (List.take 32 (List.drop 32 base0_0267_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0267_chunk2 : Leaf.unkPartM base0_0267_leaf base0_0267_leafM (List.take 32 (List.drop 64 base0_0267_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0267_chunk3 : Leaf.unkPartM base0_0267_leaf base0_0267_leafM (List.take 32 (List.drop 96 base0_0267_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0267_rest : Leaf.restPart base0_0267 base0_0267_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0267_checked : Leaf.check base0_0267 [] base0_0267_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0267) (ok := base0_0267_leaf) (chunks := [(List.take 32 base0_0267_U), (List.take 32 (List.drop 32 base0_0267_U)), (List.take 32 (List.drop 64 base0_0267_U)), (List.take 32 (List.drop 96 base0_0267_U))]) base0_0267_ok rfl ?_ base0_0267_leafM_ok ?_ base0_0267_rest
  · rw [base0_0267_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0267_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0267_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0267_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0267_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 268. A private group that is empty is not listed. -/
def base0_0268 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 2}, {1, 4}, {1, 5}, {2, 4}, {2, 5}, {3, 5}],
   [8, 4, 3, 3, 3, 2, 1, 2, 1, 1, 1, 1, 1, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0268_nz : NeZero base0_0268.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0268_U : List (Fin base0_0268.n × Fin base0_0268.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (11 : Fin 14))]

theorem base0_0268_unknowns : base0_0268.unknownList = base0_0268_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0268_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.paircap 4 6), 1), (.pos (.paircap 4 10), 1), (.pos (.paircap 4 12), 1),
    (.pos (.impossibleFloor {0, 4} [0, 1, 5, 7]), 3), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7, 11]), 1),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 9, 11]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8, 10, 12]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10, 13]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 12, 13]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 4), 1),
    (.pos (.pair 1 2 (none : Option (Fin 14))), 1), (.pos (.pair 1 3 (none : Option (Fin 14))), 1), (.pos (.pair 1 4 (none : Option (Fin 14))), 1),
    (.pos (.nosilent 0 8 2 3), 1), (.pos (.pair 4 5 (none : Option (Fin 14))), 1), (.pos (.sees 0 4 [5, 7, 9, 11]), 1),
    (.pos (.sees 0 5 [6, 10, 12, 13]), 1), (.pos (.sees 1 5 [6, 10, 12, 13]), 1), (.pos (.sees 5 5 [6, 10, 12, 13]), 1),
    (.pos (.sees 6 4 [5, 7, 9, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0268_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [679], [2219], [2861], [5453], [9301], [12377], [], [], [], [], [], [], [], [2720], [13376], [13376], [13376], [2720]]

/-- The masks are those of the entries. -/
theorem base0_0268_leafM_ok : base0_0268_leafM = base0_0268_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0268_plainE : base0_0268.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0268_inj : Function.Injective base0_0268.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0268_ok : Leaf.okPart base0_0268 [] base0_0268_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0268_chunk0 : Leaf.unkPartM base0_0268_leaf base0_0268_leafM (List.take 32 base0_0268_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0268_chunk1 : Leaf.unkPartM base0_0268_leaf base0_0268_leafM (List.take 32 (List.drop 32 base0_0268_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0268_chunk2 : Leaf.unkPartM base0_0268_leaf base0_0268_leafM (List.take 32 (List.drop 64 base0_0268_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0268_chunk3 : Leaf.unkPartM base0_0268_leaf base0_0268_leafM (List.take 32 (List.drop 96 base0_0268_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0268_chunk4 : Leaf.unkPartM base0_0268_leaf base0_0268_leafM (List.take 32 (List.drop 128 base0_0268_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0268_rest : Leaf.restPart base0_0268 base0_0268_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0268_checked : Leaf.check base0_0268 [] base0_0268_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0268) (ok := base0_0268_leaf) (chunks := [(List.take 32 base0_0268_U), (List.take 32 (List.drop 32 base0_0268_U)), (List.take 32 (List.drop 64 base0_0268_U)), (List.take 32 (List.drop 96 base0_0268_U)), (List.take 32 (List.drop 128 base0_0268_U))]) base0_0268_ok rfl ?_ base0_0268_leafM_ok ?_ base0_0268_rest
  · rw [base0_0268_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0268_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0268_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0268_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0268_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0268_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 269. A private group that is empty is not listed. -/
def base0_0269 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 2}, {1, 4}, {1, 5}, {2, 5}, {3, 4}, {3, 5}],
   [8, 4, 3, 3, 3, 2, 1, 2, 1, 1, 1, 2, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0269_nz : NeZero base0_0269.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0269_U : List (Fin base0_0269.n × Fin base0_0269.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base0_0269_unknowns : base0_0269.unknownList = base0_0269_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0269_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.cap 6), 1), (.pos (.impossibleFloor {0, 4} [0, 1, 5, 7]), 4), (.pos (.floor {1, 2} [0, 2, 3, 8]), 1),
    (.pos (.floor {2, 3} [0, 3, 4]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 12]), 1),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8, 10, 11]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 12]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10, 13]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13]), 1), (.pos (.contact 0 1), 3), (.pos (.contact 0 3), 1),
    (.pos (.pair 1 2 (none : Option (Fin 14))), 1), (.pos (.pair 1 3 (none : Option (Fin 14))), 2), (.pos (.pair 1 4 (none : Option (Fin 14))), 1),
    (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.nosilent 0 8 2 3), 2), (.pos (.sees 0 4 [5, 7, 9, 12]), 2),
    (.pos (.sees 0 5 [6, 10, 11, 13]), 2), (.pos (.sees 1 5 [6, 10, 11, 13]), 1), (.pos (.sees 3 4 [5, 7, 9, 12]), 1),
    (.pos (.sees 5 5 [6, 10, 11, 13]), 1), (.pos (.sees 6 4 [5, 7, 9, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0269_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [269], [25], [679], [4275], [3405], [4661], [9301], [10329], [], [], [], [], [], [], [], [4768], [11328], [11328], [4768], [11328], [4768]]

/-- The masks are those of the entries. -/
theorem base0_0269_leafM_ok : base0_0269_leafM = base0_0269_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0269_plainE : base0_0269.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0269_inj : Function.Injective base0_0269.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0269_ok : Leaf.okPart base0_0269 [] base0_0269_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0269_chunk0 : Leaf.unkPartM base0_0269_leaf base0_0269_leafM (List.take 32 base0_0269_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0269_chunk1 : Leaf.unkPartM base0_0269_leaf base0_0269_leafM (List.take 32 (List.drop 32 base0_0269_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0269_chunk2 : Leaf.unkPartM base0_0269_leaf base0_0269_leafM (List.take 32 (List.drop 64 base0_0269_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0269_chunk3 : Leaf.unkPartM base0_0269_leaf base0_0269_leafM (List.take 32 (List.drop 96 base0_0269_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0269_chunk4 : Leaf.unkPartM base0_0269_leaf base0_0269_leafM (List.take 32 (List.drop 128 base0_0269_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0269_rest : Leaf.restPart base0_0269 base0_0269_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0269_checked : Leaf.check base0_0269 [] base0_0269_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0269) (ok := base0_0269_leaf) (chunks := [(List.take 32 base0_0269_U), (List.take 32 (List.drop 32 base0_0269_U)), (List.take 32 (List.drop 64 base0_0269_U)), (List.take 32 (List.drop 96 base0_0269_U)), (List.take 32 (List.drop 128 base0_0269_U))]) base0_0269_ok rfl ?_ base0_0269_leafM_ok ?_ base0_0269_rest
  · rw [base0_0269_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0269_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0269_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0269_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0269_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0269_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 270. A private group that is empty is not listed. -/
def base0_0270 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 2}, {1, 5}, {2, 5}, {3, 4}, {3, 5}],
   [8, 4, 3, 3, 3, 2, 1, 2, 1, 2, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0270_nz : NeZero base0_0270.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0270_U : List (Fin base0_0270.n × Fin base0_0270.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (6 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base0_0270_unknowns : base0_0270.unknownList = base0_0270_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0270_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 6), (.pos (.cap 2), 3), (.pos (.cap 3), 1),
    (.pos (.cap 5), 4), (.pos (.cap 6), 2), (.pos (.cap 9), 2),
    (.pos (.paircap 6 8), 1), (.pos (.impossibleFloor {0, 4} [0, 1, 5, 7]), 6), (.pos (.floor {1, 2} [0, 2, 3, 8]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 11]), 2), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7]), 3), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7]), 1),
    (.pos (.impossibleFloor {0, 3, 4} [0, 1, 4, 5, 7, 11]), 6), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8, 9, 10]), 3), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 11, 12]), 2),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 3), 2), (.pos (.contact 0 4), 2),
    (.pos (.nosilent 0 8 2 3), 2), (.pos (.sees 0 4 [5, 7, 11]), 2), (.pos (.sees 0 5 [6, 9, 10, 12]), 3),
    (.pos (.sees 2 3 [4, 11, 12]), 1), (.pos (.sees 3 3 [4, 11, 12]), 1), (.pos (.sees 5 1 [2, 8, 9]), 2),
    (.pos (.sees 5 2 [3, 8, 10]), 2), (.pos (.sees 5 5 [6, 9, 10, 12]), 2), (.pos (.sees 6 0 [1, 7]), 2),
    (.pos (.sees 9 0 [1, 7]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0270_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [269], [2097], [167], [171], [], [1869], [6773], [], [], [], [], [2208], [5696], [6160], [6160], [772], [1288], [5696], [130], [130]]

/-- The masks are those of the entries. -/
theorem base0_0270_leafM_ok : base0_0270_leafM = base0_0270_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0270_plainE : base0_0270.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0270_inj : Function.Injective base0_0270.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0270_ok : Leaf.okPart base0_0270 [] base0_0270_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0270_chunk0 : Leaf.unkPartM base0_0270_leaf base0_0270_leafM (List.take 32 base0_0270_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0270_chunk1 : Leaf.unkPartM base0_0270_leaf base0_0270_leafM (List.take 32 (List.drop 32 base0_0270_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0270_chunk2 : Leaf.unkPartM base0_0270_leaf base0_0270_leafM (List.take 32 (List.drop 64 base0_0270_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0270_chunk3 : Leaf.unkPartM base0_0270_leaf base0_0270_leafM (List.take 32 (List.drop 96 base0_0270_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0270_rest : Leaf.restPart base0_0270 base0_0270_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0270_checked : Leaf.check base0_0270 [] base0_0270_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0270) (ok := base0_0270_leaf) (chunks := [(List.take 32 base0_0270_U), (List.take 32 (List.drop 32 base0_0270_U)), (List.take 32 (List.drop 64 base0_0270_U)), (List.take 32 (List.drop 96 base0_0270_U))]) base0_0270_ok rfl ?_ base0_0270_leafM_ok ?_ base0_0270_rest
  · rw [base0_0270_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0270_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0270_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0270_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0270_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 271. A private group that is empty is not listed. -/
def base0_0271 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {0, 5}, {1, 2}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 3, 1, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0271_nz : NeZero base0_0271.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0271_U : List (Fin base0_0271.n × Fin base0_0271.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base0_0271_unknowns : base0_0271.unknownList = base0_0271_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0271_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.cap 6), 1), (.pos (.paircap 2 3), 4),
    (.pos (.impossibleFloor {1, 2} [0, 2, 3, 9]), 4), (.pos (.innerFloor {1, 2} [0, 2, 3, 9]), 2), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 9]), 4),
    (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 10]), 1), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8, 11]), 1), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 7, 8, 12]), 1),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11, 12]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 4), 1), (.pos (.contact 0 5), 1),
    (.pos (.pair 1 3 (none : Option (Fin 13))), 1), (.pos (.nosilent 0 7 1 5), 2), (.pos (.sees 0 5 [6, 8, 11, 12]), 2),
    (.pos (.sees 1 1 [2, 9]), 1), (.pos (.sees 6 2 [3, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0271_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [525], [], [1203], [2387], [4579], [541], [557], [7281], [], [], [], [], [], [6464], [516], [520]]

/-- The masks are those of the entries. -/
theorem base0_0271_leafM_ok : base0_0271_leafM = base0_0271_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0271_plainE : base0_0271.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0271_inj : Function.Injective base0_0271.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0271_ok : Leaf.okPart base0_0271 [] base0_0271_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0271_chunk0 : Leaf.unkPartM base0_0271_leaf base0_0271_leafM (List.take 32 base0_0271_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0271_chunk1 : Leaf.unkPartM base0_0271_leaf base0_0271_leafM (List.take 32 (List.drop 32 base0_0271_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0271_chunk2 : Leaf.unkPartM base0_0271_leaf base0_0271_leafM (List.take 32 (List.drop 64 base0_0271_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0271_chunk3 : Leaf.unkPartM base0_0271_leaf base0_0271_leafM (List.take 32 (List.drop 96 base0_0271_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0271_rest : Leaf.restPart base0_0271 base0_0271_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0271_checked : Leaf.check base0_0271 [] base0_0271_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0271) (ok := base0_0271_leaf) (chunks := [(List.take 32 base0_0271_U), (List.take 32 (List.drop 32 base0_0271_U)), (List.take 32 (List.drop 64 base0_0271_U)), (List.take 32 (List.drop 96 base0_0271_U))]) base0_0271_ok rfl ?_ base0_0271_leafM_ok ?_ base0_0271_rest
  · rw [base0_0271_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0271_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0271_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0271_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0271_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 272. A private group that is empty is not listed. -/
def base0_0272 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {2, 3}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 2, 1, 1, 1, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0272_nz : NeZero base0_0272.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0272_U : List (Fin base0_0272.n × Fin base0_0272.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (11 : Fin 14))]

theorem base0_0272_unknowns : base0_0272.unknownList = base0_0272_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0272_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 2), (.pos (.cap 2), 2),
    (.pos (.paircap 5 6), 2), (.pos (.paircap 5 8), 2), (.pos (.paircap 6 7), 2),
    (.pos (.impossibleFloor {1, 2} [0, 2, 3, 9]), 3), (.pos (.floor {1, 3} [0, 2, 4, 10]), 2), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 9]), 2),
    (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 7, 8, 13]), 2), (.pos (.impossibleFloor {1, 2, 3} [0, 2, 3, 4, 9, 10, 11]), 3), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1), (.pos (.contact 0 5), 1),
    (.pos (.pair 1 2 (none : Option (Fin 14))), 1), (.pos (.nosilent 0 7 1 5), 1), (.pos (.nosilent 0 9 2 3), 1),
    (.pos (.pair 2 5 (none : Option (Fin 14))), 1), (.pos (.nosilent 0 11 3 4), 2), (.pos (.sees 0 3 [4, 10, 11, 12]), 1),
    (.pos (.sees 0 5 [6, 8, 12, 13]), 1), (.pos (.sees 1 3 [4, 10, 11, 12]), 2), (.pos (.sees 2 0 [1, 7, 8]), 1),
    (.pos (.sees 2 4 [5, 7, 13]), 1), (.pos (.sees 2 5 [6, 8, 12, 13]), 1), (.pos (.sees 11 1 [2, 9, 10]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0272_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [1045], [527], [8675], [], [], [], [], [], [], [], [], [], [], [7184], [12608], [7184], [386], [8352], [12608], [1540]]

/-- The masks are those of the entries. -/
theorem base0_0272_leafM_ok : base0_0272_leafM = base0_0272_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0272_plainE : base0_0272.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0272_inj : Function.Injective base0_0272.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0272_ok : Leaf.okPart base0_0272 [] base0_0272_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0272_chunk0 : Leaf.unkPartM base0_0272_leaf base0_0272_leafM (List.take 32 base0_0272_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0272_chunk1 : Leaf.unkPartM base0_0272_leaf base0_0272_leafM (List.take 32 (List.drop 32 base0_0272_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0272_chunk2 : Leaf.unkPartM base0_0272_leaf base0_0272_leafM (List.take 32 (List.drop 64 base0_0272_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0272_chunk3 : Leaf.unkPartM base0_0272_leaf base0_0272_leafM (List.take 32 (List.drop 96 base0_0272_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0272_chunk4 : Leaf.unkPartM base0_0272_leaf base0_0272_leafM (List.take 32 (List.drop 128 base0_0272_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0272_rest : Leaf.restPart base0_0272 base0_0272_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0272_checked : Leaf.check base0_0272 [] base0_0272_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0272) (ok := base0_0272_leaf) (chunks := [(List.take 32 base0_0272_U), (List.take 32 (List.drop 32 base0_0272_U)), (List.take 32 (List.drop 64 base0_0272_U)), (List.take 32 (List.drop 96 base0_0272_U)), (List.take 32 (List.drop 128 base0_0272_U))]) base0_0272_ok rfl ?_ base0_0272_leafM_ok ?_ base0_0272_rest
  · rw [base0_0272_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0272_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0272_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0272_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0272_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0272_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 273. A private group that is empty is not listed. -/
def base0_0273 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 2, 1, 1, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0273_nz : NeZero base0_0273.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0273_U : List (Fin base0_0273.n × Fin base0_0273.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base0_0273_unknowns : base0_0273.unknownList = base0_0273_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0273_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 2), (.pos (.cap 3), 1),
    (.pos (.cap 9), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3, 9]), 2), (.pos (.floor {1, 3} [0, 2, 4, 10]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 9]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 10]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9, 11]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 5), 2),
    (.pos (.sees 0 5 [6, 8, 12, 13]), 2), (.pos (.sees 2 0 [1, 7, 8]), 1), (.pos (.sees 2 4 [5, 7, 11, 13]), 1),
    (.pos (.sees 2 5 [6, 8, 12, 13]), 1), (.pos (.sees 3 5 [6, 8, 12, 13]), 1), (.pos (.sees 7 2 [3, 9, 11]), 1),
    (.pos (.sees 9 5 [6, 8, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0273_leafM : List (List ℕ) :=
  [[], [], [], [], [], [1045], [527], [1565], [2605], [], [], [], [12608], [386], [10400], [12608], [12608], [2568], [12608]]

/-- The masks are those of the entries. -/
theorem base0_0273_leafM_ok : base0_0273_leafM = base0_0273_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0273_plainE : base0_0273.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0273_inj : Function.Injective base0_0273.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0273_ok : Leaf.okPart base0_0273 [] base0_0273_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0273_chunk0 : Leaf.unkPartM base0_0273_leaf base0_0273_leafM (List.take 32 base0_0273_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0273_chunk1 : Leaf.unkPartM base0_0273_leaf base0_0273_leafM (List.take 32 (List.drop 32 base0_0273_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0273_chunk2 : Leaf.unkPartM base0_0273_leaf base0_0273_leafM (List.take 32 (List.drop 64 base0_0273_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0273_chunk3 : Leaf.unkPartM base0_0273_leaf base0_0273_leafM (List.take 32 (List.drop 96 base0_0273_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0273_chunk4 : Leaf.unkPartM base0_0273_leaf base0_0273_leafM (List.take 32 (List.drop 128 base0_0273_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0273_rest : Leaf.restPart base0_0273 base0_0273_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0273_checked : Leaf.check base0_0273 [] base0_0273_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0273) (ok := base0_0273_leaf) (chunks := [(List.take 32 base0_0273_U), (List.take 32 (List.drop 32 base0_0273_U)), (List.take 32 (List.drop 64 base0_0273_U)), (List.take 32 (List.drop 96 base0_0273_U)), (List.take 32 (List.drop 128 base0_0273_U))]) base0_0273_ok rfl ?_ base0_0273_leafM_ok ?_ base0_0273_rest
  · rw [base0_0273_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0273_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0273_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0273_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0273_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0273_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 274. A private group that is empty is not listed. -/
def base0_0274 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 2, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0274_nz : NeZero base0_0274.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0274_U : List (Fin base0_0274.n × Fin base0_0274.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (14 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (10 : Fin 15))]

theorem base0_0274_unknowns : base0_0274.unknownList = base0_0274_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0274_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 7), (.pos (.cap 1), 2),
    (.pos (.cap 2), 5), (.pos (.cap 3), 2), (.pos (.cap 4), 3),
    (.pos (.cap 5), 1), (.pos (.cap 9), 1), (.pos (.cap 10), 2),
    (.pos (.paircap 6 7), 1), (.pos (.paircap 6 12), 1), (.pos (.paircap 7 11), 1),
    (.pos (.paircap 7 13), 1), (.pos (.paircap 8 12), 1), (.pos (.paircap 11 12), 1),
    (.pos (.floor {0, 4} [0, 1, 5, 7]), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3, 9]), 7), (.pos (.floor {1, 3} [0, 2, 4, 10]), 2),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 9]), 2), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 12]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 10]), 3),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10, 12]), 2), (.pos (.floor {0, 2, 3, 5} [0, 1, 3, 4, 6, 8, 11, 13]), 1),
    (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 5), 1), (.pos (.pair 1 2 (none : Option (Fin 15))), 2), (.pos (.pair 1 4 (none : Option (Fin 15))), 2),
    (.pos (.nosilent 0 7 1 5), 3), (.pos (.nosilent 0 9 2 3), 1), (.pos (.nosilent 0 10 2 4), 1),
    (.pos (.sees 0 4 [5, 7, 12, 14]), 1), (.pos (.sees 0 5 [6, 8, 11, 13, 14]), 5), (.pos (.sees 2 0 [1, 7, 8]), 2),
    (.pos (.sees 2 4 [5, 7, 12, 14]), 2), (.pos (.sees 2 5 [6, 8, 11, 13, 14]), 2), (.pos (.sees 3 4 [5, 7, 12, 14]), 1),
    (.pos (.sees 4 5 [6, 8, 11, 13, 14]), 1), (.pos (.sees 10 0 [1, 7, 8]), 1), (.pos (.sees 11 1 [2, 9, 10]), 1),
    (.pos (.sees 14 0 [1, 7, 8]), 1), (.pos (.sees 14 3 [4, 10, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0274_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [163], [], [1045], [527], [4275], [1565], [557], [5173], [10587], [], [], [], [], [], [], [], [], [], [20640], [26944], [386], [20640], [26944], [20640], [26944], [386], [1540], [386], [13328]]

/-- The masks are those of the entries. -/
theorem base0_0274_leafM_ok : base0_0274_leafM = base0_0274_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0274_plainE : base0_0274.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0274_inj : Function.Injective base0_0274.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0274_ok : Leaf.okPart base0_0274 [] base0_0274_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0274_chunk0 : Leaf.unkPartM base0_0274_leaf base0_0274_leafM (List.take 32 base0_0274_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0274_chunk1 : Leaf.unkPartM base0_0274_leaf base0_0274_leafM (List.take 32 (List.drop 32 base0_0274_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0274_chunk2 : Leaf.unkPartM base0_0274_leaf base0_0274_leafM (List.take 32 (List.drop 64 base0_0274_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0274_chunk3 : Leaf.unkPartM base0_0274_leaf base0_0274_leafM (List.take 32 (List.drop 96 base0_0274_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0274_chunk4 : Leaf.unkPartM base0_0274_leaf base0_0274_leafM (List.take 32 (List.drop 128 base0_0274_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0274_rest : Leaf.restPart base0_0274 base0_0274_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0274_checked : Leaf.check base0_0274 [] base0_0274_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0274) (ok := base0_0274_leaf) (chunks := [(List.take 32 base0_0274_U), (List.take 32 (List.drop 32 base0_0274_U)), (List.take 32 (List.drop 64 base0_0274_U)), (List.take 32 (List.drop 96 base0_0274_U)), (List.take 32 (List.drop 128 base0_0274_U))]) base0_0274_ok rfl ?_ base0_0274_leafM_ok ?_ base0_0274_rest
  · rw [base0_0274_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0274_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0274_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0274_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0274_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0274_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 275. A private group that is empty is not listed. -/
def base0_0275 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {0, 5}, {1, 2}, {1, 4}, {2, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 2, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0275_nz : NeZero base0_0275.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0275_U : List (Fin base0_0275.n × Fin base0_0275.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base0_0275_unknowns : base0_0275.unknownList = base0_0275_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0275_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.paircap 4 6), 2), (.pos (.paircap 4 8), 1), (.pos (.paircap 8 10), 1),
    (.pos (.impossibleFloor {1, 2} [0, 2, 3, 9]), 4), (.pos (.floor {2, 3} [0, 3, 4]), 1), (.pos (.floor {3, 5} [0, 4, 6, 12]), 2),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 9]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7, 11]), 1), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8, 12]), 1),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9, 10, 11]), 1), (.pos (.floor {0, 1, 4, 5} [0, 1, 2, 5, 6, 7, 8, 10, 13]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 1), (.pos (.nosilent 0 9 2 3), 2),
    (.pos (.sees 0 4 [5, 7, 10, 11, 13]), 2), (.pos (.sees 0 5 [6, 8, 12, 13]), 1), (.pos (.sees 2 3 [4, 12]), 1),
    (.pos (.sees 3 5 [6, 8, 12, 13]), 1), (.pos (.sees 5 3 [4, 12]), 1), (.pos (.sees 6 2 [3, 9, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0275_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [25], [4177], [527], [2219], [4435], [3629], [9703], [], [], [], [], [11424], [12608], [4112], [12608], [4112], [2568]]

/-- The masks are those of the entries. -/
theorem base0_0275_leafM_ok : base0_0275_leafM = base0_0275_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0275_plainE : base0_0275.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0275_inj : Function.Injective base0_0275.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0275_ok : Leaf.okPart base0_0275 [] base0_0275_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0275_chunk0 : Leaf.unkPartM base0_0275_leaf base0_0275_leafM (List.take 32 base0_0275_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0275_chunk1 : Leaf.unkPartM base0_0275_leaf base0_0275_leafM (List.take 32 (List.drop 32 base0_0275_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0275_chunk2 : Leaf.unkPartM base0_0275_leaf base0_0275_leafM (List.take 32 (List.drop 64 base0_0275_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0275_chunk3 : Leaf.unkPartM base0_0275_leaf base0_0275_leafM (List.take 32 (List.drop 96 base0_0275_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0275_chunk4 : Leaf.unkPartM base0_0275_leaf base0_0275_leafM (List.take 32 (List.drop 128 base0_0275_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0275_rest : Leaf.restPart base0_0275 base0_0275_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0275_checked : Leaf.check base0_0275 [] base0_0275_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0275) (ok := base0_0275_leaf) (chunks := [(List.take 32 base0_0275_U), (List.take 32 (List.drop 32 base0_0275_U)), (List.take 32 (List.drop 64 base0_0275_U)), (List.take 32 (List.drop 96 base0_0275_U)), (List.take 32 (List.drop 128 base0_0275_U))]) base0_0275_ok rfl ?_ base0_0275_leafM_ok ?_ base0_0275_rest
  · rw [base0_0275_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0275_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0275_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0275_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0275_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0275_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 276. A private group that is empty is not listed. -/
def base0_0276 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {0, 5}, {1, 2}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0276_nz : NeZero base0_0276.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0276_U : List (Fin base0_0276.n × Fin base0_0276.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base0_0276_unknowns : base0_0276.unknownList = base0_0276_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0276_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 4), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3, 9]), 2),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 9]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9]), 1), (.pos (.floor {0, 1, 3, 4} [0, 1, 2, 4, 5, 7, 10, 12]), 1),
    (.pos (.floor {0, 2, 3, 5} [0, 1, 3, 4, 6, 8, 11, 13]), 1), (.pos (.sees 0 4 [5, 7, 10, 12, 14]), 1), (.pos (.sees 0 5 [6, 8, 11, 13, 14]), 1),
    (.pos (.sees 2 5 [6, 8, 11, 13, 14]), 1), (.pos (.sees 3 4 [5, 7, 10, 12, 14]), 1), (.pos (.sees 14 0 [1, 7, 8]), 1),
    (.pos (.sees 14 3 [4, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0276_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [527], [541], [5303], [10587], [21664], [26944], [26944], [21664], [386], [12304]]

/-- The masks are those of the entries. -/
theorem base0_0276_leafM_ok : base0_0276_leafM = base0_0276_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0276_plainE : base0_0276.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0276_inj : Function.Injective base0_0276.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0276_ok : Leaf.okPart base0_0276 [] base0_0276_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0276_chunk0 : Leaf.unkPartM base0_0276_leaf base0_0276_leafM (List.take 32 base0_0276_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0276_chunk1 : Leaf.unkPartM base0_0276_leaf base0_0276_leafM (List.take 32 (List.drop 32 base0_0276_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0276_chunk2 : Leaf.unkPartM base0_0276_leaf base0_0276_leafM (List.take 32 (List.drop 64 base0_0276_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0276_chunk3 : Leaf.unkPartM base0_0276_leaf base0_0276_leafM (List.take 32 (List.drop 96 base0_0276_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0276_chunk4 : Leaf.unkPartM base0_0276_leaf base0_0276_leafM (List.take 32 (List.drop 128 base0_0276_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0276_rest : Leaf.restPart base0_0276 base0_0276_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0276_checked : Leaf.check base0_0276 [] base0_0276_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0276) (ok := base0_0276_leaf) (chunks := [(List.take 32 base0_0276_U), (List.take 32 (List.drop 32 base0_0276_U)), (List.take 32 (List.drop 64 base0_0276_U)), (List.take 32 (List.drop 96 base0_0276_U)), (List.take 32 (List.drop 128 base0_0276_U))]) base0_0276_ok rfl ?_ base0_0276_leafM_ok ?_ base0_0276_rest
  · rw [base0_0276_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0276_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0276_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0276_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0276_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0276_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 277. A private group that is empty is not listed. -/
def base0_0277 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {0, 5}, {1, 2}, {1, 5}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 2, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0277_nz : NeZero base0_0277.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0277_U : List (Fin base0_0277.n × Fin base0_0277.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base0_0277_unknowns : base0_0277.unknownList = base0_0277_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0277_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 5), 1), (.pos (.floor {1} [0, 2]), 1),
    (.pos (.impossibleFloor {1, 2} [0, 2, 3, 9]), 1), (.pos (.floor {3, 4} [0, 4, 5, 12]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 5), 1), (.pos (.nosilent 0 9 2 3), 1),
    (.pos (.sees 0 5 [6, 8, 10, 11, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0277_leafM : List (List ℕ) :=
  [[], [], [5], [], [4145], [], [], [], [], [27968]]

/-- The masks are those of the entries. -/
theorem base0_0277_leafM_ok : base0_0277_leafM = base0_0277_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0277_plainE : base0_0277.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0277_inj : Function.Injective base0_0277.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0277_ok : Leaf.okPart base0_0277 [] base0_0277_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0277_chunk0 : Leaf.unkPartM base0_0277_leaf base0_0277_leafM (List.take 32 base0_0277_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0277_chunk1 : Leaf.unkPartM base0_0277_leaf base0_0277_leafM (List.take 32 (List.drop 32 base0_0277_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0277_chunk2 : Leaf.unkPartM base0_0277_leaf base0_0277_leafM (List.take 32 (List.drop 64 base0_0277_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0277_chunk3 : Leaf.unkPartM base0_0277_leaf base0_0277_leafM (List.take 32 (List.drop 96 base0_0277_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0277_chunk4 : Leaf.unkPartM base0_0277_leaf base0_0277_leafM (List.take 32 (List.drop 128 base0_0277_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0277_rest : Leaf.restPart base0_0277 base0_0277_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0277_checked : Leaf.check base0_0277 [] base0_0277_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0277) (ok := base0_0277_leaf) (chunks := [(List.take 32 base0_0277_U), (List.take 32 (List.drop 32 base0_0277_U)), (List.take 32 (List.drop 64 base0_0277_U)), (List.take 32 (List.drop 96 base0_0277_U)), (List.take 32 (List.drop 128 base0_0277_U))]) base0_0277_ok rfl ?_ base0_0277_leafM_ok ?_ base0_0277_rest
  · rw [base0_0277_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0277_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0277_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0277_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0277_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0277_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 278. A private group that is empty is not listed. -/
def base0_0278 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0278_nz : NeZero base0_0278.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0278_U : List (Fin base0_0278.n × Fin base0_0278.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (9 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (7 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (7 : Fin 16)), ((3 : Fin 16), (8 : Fin 16)), ((3 : Fin 16), (10 : Fin 16)), ((3 : Fin 16), (11 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (8 : Fin 16)), ((4 : Fin 16), (9 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (13 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (8 : Fin 16)), ((5 : Fin 16), (9 : Fin 16)), ((5 : Fin 16), (10 : Fin 16)), ((5 : Fin 16), (12 : Fin 16)), ((5 : Fin 16), (13 : Fin 16)), ((5 : Fin 16), (14 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (11 : Fin 16)), ((6 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (2 : Fin 16)), ((7 : Fin 16), (3 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (9 : Fin 16)), ((7 : Fin 16), (10 : Fin 16)), ((7 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (3 : Fin 16)), ((8 : Fin 16), (4 : Fin 16)), ((8 : Fin 16), (5 : Fin 16)), ((8 : Fin 16), (9 : Fin 16)), ((8 : Fin 16), (10 : Fin 16)), ((8 : Fin 16), (11 : Fin 16)), ((8 : Fin 16), (12 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (1 : Fin 16)), ((9 : Fin 16), (4 : Fin 16)), ((9 : Fin 16), (5 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (7 : Fin 16)), ((9 : Fin 16), (8 : Fin 16)), ((9 : Fin 16), (14 : Fin 16)), ((9 : Fin 16), (15 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (3 : Fin 16)), ((10 : Fin 16), (5 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (7 : Fin 16)), ((10 : Fin 16), (8 : Fin 16)), ((10 : Fin 16), (13 : Fin 16)), ((10 : Fin 16), (15 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (3 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (6 : Fin 16)), ((11 : Fin 16), (8 : Fin 16)), ((11 : Fin 16), (12 : Fin 16)), ((11 : Fin 16), (13 : Fin 16)), ((11 : Fin 16), (14 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (5 : Fin 16)), ((12 : Fin 16), (6 : Fin 16)), ((12 : Fin 16), (7 : Fin 16)), ((12 : Fin 16), (8 : Fin 16)), ((12 : Fin 16), (11 : Fin 16)), ((12 : Fin 16), (15 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (4 : Fin 16)), ((13 : Fin 16), (5 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (10 : Fin 16)), ((13 : Fin 16), (11 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (5 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (9 : Fin 16)), ((14 : Fin 16), (11 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (9 : Fin 16)), ((15 : Fin 16), (10 : Fin 16)), ((15 : Fin 16), (12 : Fin 16))]

theorem base0_0278_unknowns : base0_0278.unknownList = base0_0278_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0278_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.floor {1, 2} [0, 2, 3, 9]), 1), (.pos (.floor {1, 3} [0, 2, 4, 10]), 1), (.pos (.floor {1, 4} [0, 2, 5, 11]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 3), 1), (.pos (.contact 0 5), 1),
    (.pos (.pair 1 2 (none : Option (Fin 16))), 1), (.pos (.nosilent 0 7 1 5), 2), (.pos (.nosilent 0 9 2 3), 1),
    (.pos (.nosilent 0 10 2 4), 1), (.pos (.nosilent 0 12 3 4), 2), (.pos (.sees 0 5 [6, 8, 13, 14, 15]), 2),
    (.pos (.sees 2 5 [6, 8, 13, 14, 15]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0278_leafM : List (List ℕ) :=
  [[], [], [17], [525], [1045], [2085], [], [], [], [], [], [], [], [], [57664], [57664]]

/-- The masks are those of the entries. -/
theorem base0_0278_leafM_ok : base0_0278_leafM = base0_0278_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0278_plainE : base0_0278.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0278_inj : Function.Injective base0_0278.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0278_ok : Leaf.okPart base0_0278 [] base0_0278_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0278_chunk0 : Leaf.unkPartM base0_0278_leaf base0_0278_leafM (List.take 32 base0_0278_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0278_chunk1 : Leaf.unkPartM base0_0278_leaf base0_0278_leafM (List.take 32 (List.drop 32 base0_0278_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0278_chunk2 : Leaf.unkPartM base0_0278_leaf base0_0278_leafM (List.take 32 (List.drop 64 base0_0278_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0278_chunk3 : Leaf.unkPartM base0_0278_leaf base0_0278_leafM (List.take 32 (List.drop 96 base0_0278_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0278_chunk4 : Leaf.unkPartM base0_0278_leaf base0_0278_leafM (List.take 32 (List.drop 128 base0_0278_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0278_chunk5 : Leaf.unkPartM base0_0278_leaf base0_0278_leafM (List.take 32 (List.drop 160 base0_0278_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0278_rest : Leaf.restPart base0_0278 base0_0278_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0278_checked : Leaf.check base0_0278 [] base0_0278_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0278) (ok := base0_0278_leaf) (chunks := [(List.take 32 base0_0278_U), (List.take 32 (List.drop 32 base0_0278_U)), (List.take 32 (List.drop 64 base0_0278_U)), (List.take 32 (List.drop 96 base0_0278_U)), (List.take 32 (List.drop 128 base0_0278_U)), (List.take 32 (List.drop 160 base0_0278_U))]) base0_0278_ok rfl ?_ base0_0278_leafM_ok ?_ base0_0278_rest
  · rw [base0_0278_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0278_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0278_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0278_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0278_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0278_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0278_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 279. A private group that is empty is not listed. -/
def base0_0279 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {2, 4}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0279_nz : NeZero base0_0279.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0279_U : List (Fin base0_0279.n × Fin base0_0279.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (9 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (7 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (7 : Fin 16)), ((3 : Fin 16), (8 : Fin 16)), ((3 : Fin 16), (10 : Fin 16)), ((3 : Fin 16), (11 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (8 : Fin 16)), ((4 : Fin 16), (9 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (12 : Fin 16)), ((4 : Fin 16), (13 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (8 : Fin 16)), ((5 : Fin 16), (9 : Fin 16)), ((5 : Fin 16), (10 : Fin 16)), ((5 : Fin 16), (13 : Fin 16)), ((5 : Fin 16), (14 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (11 : Fin 16)), ((6 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (2 : Fin 16)), ((7 : Fin 16), (3 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (9 : Fin 16)), ((7 : Fin 16), (10 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (3 : Fin 16)), ((8 : Fin 16), (4 : Fin 16)), ((8 : Fin 16), (5 : Fin 16)), ((8 : Fin 16), (9 : Fin 16)), ((8 : Fin 16), (10 : Fin 16)), ((8 : Fin 16), (11 : Fin 16)), ((8 : Fin 16), (12 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (1 : Fin 16)), ((9 : Fin 16), (4 : Fin 16)), ((9 : Fin 16), (5 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (7 : Fin 16)), ((9 : Fin 16), (8 : Fin 16)), ((9 : Fin 16), (14 : Fin 16)), ((9 : Fin 16), (15 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (3 : Fin 16)), ((10 : Fin 16), (5 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (7 : Fin 16)), ((10 : Fin 16), (8 : Fin 16)), ((10 : Fin 16), (12 : Fin 16)), ((10 : Fin 16), (13 : Fin 16)), ((10 : Fin 16), (15 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (3 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (6 : Fin 16)), ((11 : Fin 16), (8 : Fin 16)), ((11 : Fin 16), (13 : Fin 16)), ((11 : Fin 16), (14 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (4 : Fin 16)), ((12 : Fin 16), (6 : Fin 16)), ((12 : Fin 16), (8 : Fin 16)), ((12 : Fin 16), (10 : Fin 16)), ((12 : Fin 16), (14 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (4 : Fin 16)), ((13 : Fin 16), (5 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (10 : Fin 16)), ((13 : Fin 16), (11 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (5 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (9 : Fin 16)), ((14 : Fin 16), (11 : Fin 16)), ((14 : Fin 16), (12 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (9 : Fin 16)), ((15 : Fin 16), (10 : Fin 16))]

theorem base0_0279_unknowns : base0_0279.unknownList = base0_0279_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0279_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 2), 1), (.pos (.cap 15), 1),
    (.pos (.floor {1, 2} [0, 2, 3, 9]), 1), (.pos (.floor {1, 3} [0, 2, 4, 10]), 1), (.pos (.contact 0 1), 1),
    (.pos (.pair 1 2 (none : Option (Fin 16))), 1), (.pos (.sees 0 4 [5, 7, 11, 12, 15]), 1), (.pos (.sees 0 5 [6, 8, 13, 14, 15]), 1),
    (.pos (.sees 2 4 [5, 7, 11, 12, 15]), 1), (.pos (.sees 2 5 [6, 8, 13, 14, 15]), 1), (.pos (.sees 15 0 [1, 7, 8]), 1),
    (.pos (.sees 15 2 [3, 9, 12, 13]), 1), (.pos (.sees 15 3 [4, 10, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0279_leafM : List (List ℕ) :=
  [[], [], [], [525], [1045], [], [], [39072], [57664], [39072], [57664], [386], [12808], [17424]]

/-- The masks are those of the entries. -/
theorem base0_0279_leafM_ok : base0_0279_leafM = base0_0279_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0279_plainE : base0_0279.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0279_inj : Function.Injective base0_0279.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0279_ok : Leaf.okPart base0_0279 [] base0_0279_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0279_chunk0 : Leaf.unkPartM base0_0279_leaf base0_0279_leafM (List.take 32 base0_0279_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0279_chunk1 : Leaf.unkPartM base0_0279_leaf base0_0279_leafM (List.take 32 (List.drop 32 base0_0279_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0279_chunk2 : Leaf.unkPartM base0_0279_leaf base0_0279_leafM (List.take 32 (List.drop 64 base0_0279_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0279_chunk3 : Leaf.unkPartM base0_0279_leaf base0_0279_leafM (List.take 32 (List.drop 96 base0_0279_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0279_chunk4 : Leaf.unkPartM base0_0279_leaf base0_0279_leafM (List.take 32 (List.drop 128 base0_0279_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0279_chunk5 : Leaf.unkPartM base0_0279_leaf base0_0279_leafM (List.take 32 (List.drop 160 base0_0279_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0279_rest : Leaf.restPart base0_0279 base0_0279_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0279_checked : Leaf.check base0_0279 [] base0_0279_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0279) (ok := base0_0279_leaf) (chunks := [(List.take 32 base0_0279_U), (List.take 32 (List.drop 32 base0_0279_U)), (List.take 32 (List.drop 64 base0_0279_U)), (List.take 32 (List.drop 96 base0_0279_U)), (List.take 32 (List.drop 128 base0_0279_U)), (List.take 32 (List.drop 160 base0_0279_U))]) base0_0279_ok rfl ?_ base0_0279_leafM_ok ?_ base0_0279_rest
  · rw [base0_0279_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0279_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0279_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0279_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0279_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0279_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0279_chunk5

end Erdos151
