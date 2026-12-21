import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 200 to 219 of the count triple (7, 19, 36) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 200. A private group that is empty is not listed. -/
def base2_0200 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 2}, {1, 5}, {2, 3}, {4, 5}, {3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0200_nz : NeZero base2_0200.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0200_U : List (Fin base2_0200.n × Fin base2_0200.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base2_0200_unknowns : base2_0200.unknownList = base2_0200_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0200_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.cap 7), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 9]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 8, 11]), 1),
    (.pos (.contact 0 5), 1), (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.pair 3 5 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 5 [6, 10, 12, 13]), 1), (.pos (.sees 1 5 [6, 10, 12, 13]), 1), (.pos (.sees 3 5 [6, 10, 12, 13]), 1),
    (.pos (.sees 7 4 [5, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0200_leafM : List (List ℕ) :=
  [[], [], [], [], [655], [2459], [], [], [], [13376], [13376], [13376], [12320]]

/-- The masks are those of the entries. -/
theorem base2_0200_leafM_ok : base2_0200_leafM = base2_0200_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0200_plainE : base2_0200.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0200_inj : Function.Injective base2_0200.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0200_ok : Leaf.okPart base2_0200 [] base2_0200_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0200_chunk0 : Leaf.unkPartM base2_0200_leaf base2_0200_leafM (List.take 32 base2_0200_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0200_chunk1 : Leaf.unkPartM base2_0200_leaf base2_0200_leafM (List.take 32 (List.drop 32 base2_0200_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0200_chunk2 : Leaf.unkPartM base2_0200_leaf base2_0200_leafM (List.take 32 (List.drop 64 base2_0200_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0200_chunk3 : Leaf.unkPartM base2_0200_leaf base2_0200_leafM (List.take 32 (List.drop 96 base2_0200_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0200_chunk4 : Leaf.unkPartM base2_0200_leaf base2_0200_leafM (List.take 32 (List.drop 128 base2_0200_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0200_rest : Leaf.restPart base2_0200 base2_0200_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0200_checked : Leaf.check base2_0200 [] base2_0200_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0200) (ok := base2_0200_leaf) (chunks := [(List.take 32 base2_0200_U), (List.take 32 (List.drop 32 base2_0200_U)), (List.take 32 (List.drop 64 base2_0200_U)), (List.take 32 (List.drop 96 base2_0200_U)), (List.take 32 (List.drop 128 base2_0200_U))]) base2_0200_ok rfl ?_ base2_0200_leafM_ok ?_ base2_0200_rest
  · rw [base2_0200_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0200_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0200_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0200_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0200_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0200_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 201. A private group that is empty is not listed. -/
def base2_0201 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 2}, {1, 5}, {3, 5}, {4, 5}, {2, 3, 4}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0201_nz : NeZero base2_0201.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0201_U : List (Fin base2_0201.n × Fin base2_0201.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base2_0201_unknowns : base2_0201.unknownList = base2_0201_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0201_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 5), 1), (.pos (.floor {0, 2} [0, 1, 3, 7]), 1),
    (.pos (.floor {0, 3} [0, 1, 4, 8]), 1), (.pos (.floor {1, 2} [0, 2, 3, 9]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 9]), 1),
    (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 10, 12]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 13]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 2), (.pos (.pair 1 2 (none : Option (Fin 14))), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 1 4), 1), (.pos (.pair 1 5 (none : Option (Fin 14))), 2),
    (.pos (.nosilent 0 9 2 3), 1), (.pos (.pair 2 5 (none : Option (Fin 14))), 1), (.pos (.sees 0 3 [4, 8, 11, 13]), 1),
    (.pos (.sees 0 5 [6, 10, 11, 12]), 2), (.pos (.sees 1 5 [6, 10, 11, 12]), 1), (.pos (.sees 2 3 [4, 8, 11, 13]), 1),
    (.pos (.sees 3 5 [6, 10, 11, 12]), 1), (.pos (.sees 5 2 [3, 7, 9, 13]), 1), (.pos (.sees 11 4 [5, 12, 13]), 1),
    (.pos (.sees 13 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0201_leafM : List (List ℕ) :=
  [[], [], [], [], [], [139], [275], [525], [655], [5221], [8249], [], [], [], [], [], [], [], [], [], [10512], [7232], [7232], [10512], [7232], [8840], [12320], [386]]

/-- The masks are those of the entries. -/
theorem base2_0201_leafM_ok : base2_0201_leafM = base2_0201_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0201_plainE : base2_0201.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0201_inj : Function.Injective base2_0201.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0201_ok : Leaf.okPart base2_0201 [] base2_0201_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0201_chunk0 : Leaf.unkPartM base2_0201_leaf base2_0201_leafM (List.take 32 base2_0201_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0201_chunk1 : Leaf.unkPartM base2_0201_leaf base2_0201_leafM (List.take 32 (List.drop 32 base2_0201_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0201_chunk2 : Leaf.unkPartM base2_0201_leaf base2_0201_leafM (List.take 32 (List.drop 64 base2_0201_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0201_chunk3 : Leaf.unkPartM base2_0201_leaf base2_0201_leafM (List.take 32 (List.drop 96 base2_0201_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0201_chunk4 : Leaf.unkPartM base2_0201_leaf base2_0201_leafM (List.take 32 (List.drop 128 base2_0201_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0201_rest : Leaf.restPart base2_0201 base2_0201_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0201_checked : Leaf.check base2_0201 [] base2_0201_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0201) (ok := base2_0201_leaf) (chunks := [(List.take 32 base2_0201_U), (List.take 32 (List.drop 32 base2_0201_U)), (List.take 32 (List.drop 64 base2_0201_U)), (List.take 32 (List.drop 96 base2_0201_U)), (List.take 32 (List.drop 128 base2_0201_U))]) base2_0201_ok rfl ?_ base2_0201_leafM_ok ?_ base2_0201_rest
  · rw [base2_0201_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0201_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0201_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0201_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0201_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0201_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 202. A private group that is empty is not listed. -/
def base2_0202 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 2}, {1, 5}, {3, 4}, {4, 5}, {2, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0202_nz : NeZero base2_0202.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0202_U : List (Fin base2_0202.n × Fin base2_0202.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (5 : Fin 14))]

theorem base2_0202_unknowns : base2_0202.unknownList = base2_0202_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0202_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 4), 1), (.pos (.floor {0, 3} [0, 1, 4, 8]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 11]), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 9 2 3), 1), (.pos (.pair 2 4 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 5 [6, 10, 12, 13]), 1), (.pos (.sees 4 2 [3, 7, 9, 13]), 1), (.pos (.sees 4 5 [6, 10, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0202_leafM : List (List ℕ) :=
  [[], [], [275], [2097], [], [], [], [], [], [13376], [8840], [13376]]

/-- The masks are those of the entries. -/
theorem base2_0202_leafM_ok : base2_0202_leafM = base2_0202_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0202_plainE : base2_0202.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0202_inj : Function.Injective base2_0202.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0202_ok : Leaf.okPart base2_0202 [] base2_0202_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0202_chunk0 : Leaf.unkPartM base2_0202_leaf base2_0202_leafM (List.take 32 base2_0202_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0202_chunk1 : Leaf.unkPartM base2_0202_leaf base2_0202_leafM (List.take 32 (List.drop 32 base2_0202_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0202_chunk2 : Leaf.unkPartM base2_0202_leaf base2_0202_leafM (List.take 32 (List.drop 64 base2_0202_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0202_chunk3 : Leaf.unkPartM base2_0202_leaf base2_0202_leafM (List.take 32 (List.drop 96 base2_0202_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0202_chunk4 : Leaf.unkPartM base2_0202_leaf base2_0202_leafM (List.take 32 (List.drop 128 base2_0202_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0202_rest : Leaf.restPart base2_0202 base2_0202_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0202_checked : Leaf.check base2_0202 [] base2_0202_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0202) (ok := base2_0202_leaf) (chunks := [(List.take 32 base2_0202_U), (List.take 32 (List.drop 32 base2_0202_U)), (List.take 32 (List.drop 64 base2_0202_U)), (List.take 32 (List.drop 96 base2_0202_U)), (List.take 32 (List.drop 128 base2_0202_U))]) base2_0202_ok rfl ?_ base2_0202_leafM_ok ?_ base2_0202_rest
  · rw [base2_0202_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0202_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0202_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0202_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0202_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0202_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 203. A private group that is empty is not listed. -/
def base2_0203 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 2}, {1, 5}, {2, 4}, {3, 5}, {4, 5}, {3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0203_nz : NeZero base2_0203.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0203_U : List (Fin base2_0203.n × Fin base2_0203.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base2_0203_unknowns : base2_0203.unknownList = base2_0203_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0203_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.floor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {1, 2} [0, 2, 3, 9]), 1), (.pos (.floor {2, 4} [0, 3, 5, 11]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 4), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 1 4), 2),
    (.pos (.nosilent 0 9 2 3), 1), (.pos (.pair 3 4 (none : Option (Fin 15))), 1), (.pos (.sees 0 5 [6, 10, 12, 13, 14]), 2),
    (.pos (.sees 3 5 [6, 10, 12, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0203_leafM : List (List ℕ) :=
  [[], [], [17], [139], [525], [2089], [], [], [], [], [], [], [], [], [29760], [29760]]

/-- The masks are those of the entries. -/
theorem base2_0203_leafM_ok : base2_0203_leafM = base2_0203_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0203_plainE : base2_0203.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0203_inj : Function.Injective base2_0203.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0203_ok : Leaf.okPart base2_0203 [] base2_0203_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0203_chunk0 : Leaf.unkPartM base2_0203_leaf base2_0203_leafM (List.take 32 base2_0203_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0203_chunk1 : Leaf.unkPartM base2_0203_leaf base2_0203_leafM (List.take 32 (List.drop 32 base2_0203_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0203_chunk2 : Leaf.unkPartM base2_0203_leaf base2_0203_leafM (List.take 32 (List.drop 64 base2_0203_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0203_chunk3 : Leaf.unkPartM base2_0203_leaf base2_0203_leafM (List.take 32 (List.drop 96 base2_0203_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0203_chunk4 : Leaf.unkPartM base2_0203_leaf base2_0203_leafM (List.take 32 (List.drop 128 base2_0203_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0203_rest : Leaf.restPart base2_0203 base2_0203_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0203_checked : Leaf.check base2_0203 [] base2_0203_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0203) (ok := base2_0203_leaf) (chunks := [(List.take 32 base2_0203_U), (List.take 32 (List.drop 32 base2_0203_U)), (List.take 32 (List.drop 64 base2_0203_U)), (List.take 32 (List.drop 96 base2_0203_U)), (List.take 32 (List.drop 128 base2_0203_U))]) base2_0203_ok rfl ?_ base2_0203_leafM_ok ?_ base2_0203_rest
  · rw [base2_0203_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0203_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0203_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0203_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0203_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0203_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 204. A private group that is empty is not listed. -/
def base2_0204 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 2}, {1, 5}, {3, 4}, {3, 5}, {4, 5}, {2, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0204_nz : NeZero base2_0204.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0204_U : List (Fin base2_0204.n × Fin base2_0204.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (8 : Fin 15))]

theorem base2_0204_unknowns : base2_0204.unknownList = base2_0204_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0204_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.floor {1, 2} [0, 2, 3, 9]), 1), (.pos (.floor {1, 3} [0, 2, 4]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 8]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 1 4), 1), (.pos (.nosilent 0 9 2 3), 1),
    (.pos (.sees 0 5 [6, 10, 12, 13, 14]), 2), (.pos (.sees 3 5 [6, 10, 12, 13, 14]), 1), (.pos (.sees 4 5 [6, 10, 12, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0204_leafM : List (List ℕ) :=
  [[], [], [], [525], [21], [411], [2105], [], [], [], [], [], [29760], [29760], [29760]]

/-- The masks are those of the entries. -/
theorem base2_0204_leafM_ok : base2_0204_leafM = base2_0204_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0204_plainE : base2_0204.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0204_inj : Function.Injective base2_0204.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0204_ok : Leaf.okPart base2_0204 [] base2_0204_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0204_chunk0 : Leaf.unkPartM base2_0204_leaf base2_0204_leafM (List.take 32 base2_0204_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0204_chunk1 : Leaf.unkPartM base2_0204_leaf base2_0204_leafM (List.take 32 (List.drop 32 base2_0204_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0204_chunk2 : Leaf.unkPartM base2_0204_leaf base2_0204_leafM (List.take 32 (List.drop 64 base2_0204_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0204_chunk3 : Leaf.unkPartM base2_0204_leaf base2_0204_leafM (List.take 32 (List.drop 96 base2_0204_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0204_chunk4 : Leaf.unkPartM base2_0204_leaf base2_0204_leafM (List.take 32 (List.drop 128 base2_0204_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0204_rest : Leaf.restPart base2_0204 base2_0204_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0204_checked : Leaf.check base2_0204 [] base2_0204_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0204) (ok := base2_0204_leaf) (chunks := [(List.take 32 base2_0204_U), (List.take 32 (List.drop 32 base2_0204_U)), (List.take 32 (List.drop 64 base2_0204_U)), (List.take 32 (List.drop 96 base2_0204_U)), (List.take 32 (List.drop 128 base2_0204_U))]) base2_0204_ok rfl ?_ base2_0204_leafM_ok ?_ base2_0204_rest
  · rw [base2_0204_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0204_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0204_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0204_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0204_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0204_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 205. A private group that is empty is not listed. -/
def base2_0205 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 2}, {1, 5}, {2, 5}, {3, 4}, {4, 5}, {3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0205_nz : NeZero base2_0205.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0205_U : List (Fin base2_0205.n × Fin base2_0205.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base2_0205_unknowns : base2_0205.unknownList = base2_0205_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0205_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 1 4), 1), (.pos (.nosilent 0 9 2 3), 1),
    (.pos (.sees 0 5 [6, 10, 11, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0205_leafM : List (List ℕ) :=
  [[], [9], [17], [], [], [], [], [], [], [27712]]

/-- The masks are those of the entries. -/
theorem base2_0205_leafM_ok : base2_0205_leafM = base2_0205_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0205_plainE : base2_0205.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0205_inj : Function.Injective base2_0205.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0205_ok : Leaf.okPart base2_0205 [] base2_0205_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0205_chunk0 : Leaf.unkPartM base2_0205_leaf base2_0205_leafM (List.take 32 base2_0205_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0205_chunk1 : Leaf.unkPartM base2_0205_leaf base2_0205_leafM (List.take 32 (List.drop 32 base2_0205_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0205_chunk2 : Leaf.unkPartM base2_0205_leaf base2_0205_leafM (List.take 32 (List.drop 64 base2_0205_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0205_chunk3 : Leaf.unkPartM base2_0205_leaf base2_0205_leafM (List.take 32 (List.drop 96 base2_0205_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0205_chunk4 : Leaf.unkPartM base2_0205_leaf base2_0205_leafM (List.take 32 (List.drop 128 base2_0205_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0205_rest : Leaf.restPart base2_0205 base2_0205_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0205_checked : Leaf.check base2_0205 [] base2_0205_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0205) (ok := base2_0205_leaf) (chunks := [(List.take 32 base2_0205_U), (List.take 32 (List.drop 32 base2_0205_U)), (List.take 32 (List.drop 64 base2_0205_U)), (List.take 32 (List.drop 96 base2_0205_U)), (List.take 32 (List.drop 128 base2_0205_U))]) base2_0205_ok rfl ?_ base2_0205_leafM_ok ?_ base2_0205_rest
  · rw [base2_0205_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0205_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0205_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0205_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0205_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0205_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 206. A private group that is empty is not listed. -/
def base2_0206 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 4}, {2, 5}, {3, 5}, {4, 5}, {1, 2, 3}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0206_nz : NeZero base2_0206.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0206_U : List (Fin base2_0206.n × Fin base2_0206.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base2_0206_unknowns : base2_0206.unknownList = base2_0206_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0206_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.cap 6), 1), (.pos (.paircap 7 11), 1),
    (.pos (.floor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {0, 3} [0, 1, 4, 8]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 11]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 10, 12]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12]), 1), (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 9, 13]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 2), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 3), 2), (.pos (.nosilent 0 8 1 4), 2), (.pos (.nosilent 0 9 2 5), 2),
    (.pos (.sees 0 5 [6, 10, 11, 12]), 1), (.pos (.sees 5 0 [1, 7, 8]), 1), (.pos (.sees 6 0 [1, 7, 8]), 1),
    (.pos (.sees 6 1 [2, 9, 13]), 1), (.pos (.sees 7 3 [4, 8, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0206_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [139], [275], [3161], [5225], [6257], [8765], [], [], [], [], [], [], [7232], [386], [386], [8708], [10512]]

/-- The masks are those of the entries. -/
theorem base2_0206_leafM_ok : base2_0206_leafM = base2_0206_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0206_plainE : base2_0206.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0206_inj : Function.Injective base2_0206.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0206_ok : Leaf.okPart base2_0206 [] base2_0206_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0206_chunk0 : Leaf.unkPartM base2_0206_leaf base2_0206_leafM (List.take 32 base2_0206_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0206_chunk1 : Leaf.unkPartM base2_0206_leaf base2_0206_leafM (List.take 32 (List.drop 32 base2_0206_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0206_chunk2 : Leaf.unkPartM base2_0206_leaf base2_0206_leafM (List.take 32 (List.drop 64 base2_0206_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0206_chunk3 : Leaf.unkPartM base2_0206_leaf base2_0206_leafM (List.take 32 (List.drop 96 base2_0206_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0206_chunk4 : Leaf.unkPartM base2_0206_leaf base2_0206_leafM (List.take 32 (List.drop 128 base2_0206_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0206_rest : Leaf.restPart base2_0206 base2_0206_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0206_checked : Leaf.check base2_0206 [] base2_0206_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0206) (ok := base2_0206_leaf) (chunks := [(List.take 32 base2_0206_U), (List.take 32 (List.drop 32 base2_0206_U)), (List.take 32 (List.drop 64 base2_0206_U)), (List.take 32 (List.drop 96 base2_0206_U)), (List.take 32 (List.drop 128 base2_0206_U))]) base2_0206_ok rfl ?_ base2_0206_leafM_ok ?_ base2_0206_rest
  · rw [base2_0206_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0206_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0206_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0206_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0206_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0206_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 207. A private group that is empty is not listed. -/
def base2_0207 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 5}, {2, 3}, {4, 5}, {1, 2, 3}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0207_nz : NeZero base2_0207.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0207_U : List (Fin base2_0207.n × Fin base2_0207.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base2_0207_unknowns : base2_0207.unknownList = base2_0207_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0207_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.paircap 5 6), 2),
    (.pos (.floor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {0, 3} [0, 1, 4, 8]), 1), (.pos (.floor {4, 5} [0, 5, 6, 11]), 2),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 2), (.pos (.pair 1 2 (none : Option (Fin 13))), 1),
    (.pos (.pair 1 5 (none : Option (Fin 13))), 1), (.pos (.sees 0 2 [3, 7, 10, 12]), 1), (.pos (.sees 0 3 [4, 8, 10, 12]), 1),
    (.pos (.sees 1 5 [6, 9, 11]), 1), (.pos (.sees 10 0 [1, 7, 8]), 1), (.pos (.sees 12 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0207_leafM : List (List ℕ) :=
  [[], [], [], [139], [275], [2145], [], [], [], [], [5256], [5392], [2624], [386], [386]]

/-- The masks are those of the entries. -/
theorem base2_0207_leafM_ok : base2_0207_leafM = base2_0207_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0207_plainE : base2_0207.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0207_inj : Function.Injective base2_0207.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0207_ok : Leaf.okPart base2_0207 [] base2_0207_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0207_chunk0 : Leaf.unkPartM base2_0207_leaf base2_0207_leafM (List.take 32 base2_0207_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0207_chunk1 : Leaf.unkPartM base2_0207_leaf base2_0207_leafM (List.take 32 (List.drop 32 base2_0207_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0207_chunk2 : Leaf.unkPartM base2_0207_leaf base2_0207_leafM (List.take 32 (List.drop 64 base2_0207_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0207_chunk3 : Leaf.unkPartM base2_0207_leaf base2_0207_leafM (List.take 32 (List.drop 96 base2_0207_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0207_rest : Leaf.restPart base2_0207 base2_0207_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0207_checked : Leaf.check base2_0207 [] base2_0207_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0207) (ok := base2_0207_leaf) (chunks := [(List.take 32 base2_0207_U), (List.take 32 (List.drop 32 base2_0207_U)), (List.take 32 (List.drop 64 base2_0207_U)), (List.take 32 (List.drop 96 base2_0207_U))]) base2_0207_ok rfl ?_ base2_0207_leafM_ok ?_ base2_0207_rest
  · rw [base2_0207_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0207_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0207_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0207_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0207_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 208. A private group that is empty is not listed. -/
def base2_0208 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 5}, {2, 4}, {3, 5}, {4, 5}, {1, 2, 3}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0208_nz : NeZero base2_0208.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0208_U : List (Fin base2_0208.n × Fin base2_0208.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base2_0208_unknowns : base2_0208.unknownList = base2_0208_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0208_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 8 1 4), 1),
    (.pos (.sees 0 2 [3, 7, 10, 13]), 1), (.pos (.sees 0 5 [6, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0208_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [9352], [6720]]

/-- The masks are those of the entries. -/
theorem base2_0208_leafM_ok : base2_0208_leafM = base2_0208_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0208_plainE : base2_0208.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0208_inj : Function.Injective base2_0208.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0208_ok : Leaf.okPart base2_0208 [] base2_0208_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0208_chunk0 : Leaf.unkPartM base2_0208_leaf base2_0208_leafM (List.take 32 base2_0208_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0208_chunk1 : Leaf.unkPartM base2_0208_leaf base2_0208_leafM (List.take 32 (List.drop 32 base2_0208_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0208_chunk2 : Leaf.unkPartM base2_0208_leaf base2_0208_leafM (List.take 32 (List.drop 64 base2_0208_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0208_chunk3 : Leaf.unkPartM base2_0208_leaf base2_0208_leafM (List.take 32 (List.drop 96 base2_0208_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0208_chunk4 : Leaf.unkPartM base2_0208_leaf base2_0208_leafM (List.take 32 (List.drop 128 base2_0208_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0208_rest : Leaf.restPart base2_0208 base2_0208_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0208_checked : Leaf.check base2_0208 [] base2_0208_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0208) (ok := base2_0208_leaf) (chunks := [(List.take 32 base2_0208_U), (List.take 32 (List.drop 32 base2_0208_U)), (List.take 32 (List.drop 64 base2_0208_U)), (List.take 32 (List.drop 96 base2_0208_U)), (List.take 32 (List.drop 128 base2_0208_U))]) base2_0208_ok rfl ?_ base2_0208_leafM_ok ?_ base2_0208_rest
  · rw [base2_0208_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0208_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0208_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0208_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0208_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0208_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 209. A private group that is empty is not listed. -/
def base2_0209 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 5}, {2, 3}, {3, 5}, {4, 5}, {1, 2, 4}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0209_nz : NeZero base2_0209.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0209_U : List (Fin base2_0209.n × Fin base2_0209.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (11 : Fin 14))]

theorem base2_0209_unknowns : base2_0209.unknownList = base2_0209_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0209_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 12), (.pos (.cap 1), 3),
    (.pos (.cap 2), 1), (.pos (.cap 3), 3), (.pos (.cap 4), 3),
    (.pos (.cap 5), 2), (.pos (.cap 6), 2), (.pos (.cap 11), 1),
    (.pos (.cap 12), 1), (.pos (.paircap 7 9), 1), (.pos (.paircap 8 9), 1),
    (.pos (.paircap 8 13), 1), (.pos (.paircap 9 10), 1), (.pos (.floor {0, 1} [0, 1, 2]), 3),
    (.pos (.floor {0, 2} [0, 1, 3, 7]), 3), (.pos (.floor {0, 3} [0, 1, 4, 8]), 3), (.pos (.floor {0, 4} [0, 1, 5]), 3),
    (.pos (.floor {2, 3} [0, 3, 4, 10]), 2), (.pos (.floor {3, 4} [0, 4, 5]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 8, 10]), 2),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 13]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 11]), 1),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12]), 2), (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 9, 12, 13]), 1), (.pos (.contact 0 2), 6),
    (.pos (.contact 0 4), 2), (.pos (.contact 0 5), 4), (.pos (.nosilent 0 7 1 3), 2),
    (.pos (.nosilent 0 8 1 4), 6), (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.pair 2 3 (none : Option (Fin 14))), 1),
    (.pos (.pair 2 4 (none : Option (Fin 14))), 1), (.pos (.pair 3 6 (none : Option (Fin 14))), 1), (.pos (.sees 0 2 [3, 7, 10, 13]), 4),
    (.pos (.sees 0 4 [5, 12, 13]), 1), (.pos (.sees 0 5 [6, 9, 11, 12]), 8), (.pos (.sees 1 4 [5, 12, 13]), 1),
    (.pos (.sees 1 5 [6, 9, 11, 12]), 2), (.pos (.sees 3 4 [5, 12, 13]), 1), (.pos (.sees 3 5 [6, 9, 11, 12]), 1),
    (.pos (.sees 4 1 [2, 9, 13]), 1), (.pos (.sees 4 4 [5, 12, 13]), 1), (.pos (.sees 5 2 [3, 7, 10, 13]), 1),
    (.pos (.sees 6 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0209_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [7], [139], [275], [35], [1049], [49], [1435], [8237], [2645], [3161], [6257], [12909], [], [], [], [], [], [], [], [], [], [9352], [12320], [6720], [12320], [6720], [12320], [6720], [8708], [12320], [9352], [386]]

/-- The masks are those of the entries. -/
theorem base2_0209_leafM_ok : base2_0209_leafM = base2_0209_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0209_plainE : base2_0209.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0209_inj : Function.Injective base2_0209.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0209_ok : Leaf.okPart base2_0209 [] base2_0209_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0209_chunk0 : Leaf.unkPartM base2_0209_leaf base2_0209_leafM (List.take 32 base2_0209_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0209_chunk1 : Leaf.unkPartM base2_0209_leaf base2_0209_leafM (List.take 32 (List.drop 32 base2_0209_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0209_chunk2 : Leaf.unkPartM base2_0209_leaf base2_0209_leafM (List.take 32 (List.drop 64 base2_0209_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0209_chunk3 : Leaf.unkPartM base2_0209_leaf base2_0209_leafM (List.take 32 (List.drop 96 base2_0209_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0209_chunk4 : Leaf.unkPartM base2_0209_leaf base2_0209_leafM (List.take 32 (List.drop 128 base2_0209_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0209_rest : Leaf.restPart base2_0209 base2_0209_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0209_checked : Leaf.check base2_0209 [] base2_0209_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0209) (ok := base2_0209_leaf) (chunks := [(List.take 32 base2_0209_U), (List.take 32 (List.drop 32 base2_0209_U)), (List.take 32 (List.drop 64 base2_0209_U)), (List.take 32 (List.drop 96 base2_0209_U)), (List.take 32 (List.drop 128 base2_0209_U))]) base2_0209_ok rfl ?_ base2_0209_leafM_ok ?_ base2_0209_rest
  · rw [base2_0209_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0209_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0209_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0209_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0209_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0209_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 210. A private group that is empty is not listed. -/
def base2_0210 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 5}, {2, 4}, {3, 5}, {4, 5}, {1, 2, 4}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0210_nz : NeZero base2_0210.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0210_U : List (Fin base2_0210.n × Fin base2_0210.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (11 : Fin 14))]

theorem base2_0210_unknowns : base2_0210.unknownList = base2_0210_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0210_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 8 1 4), 1),
    (.pos (.sees 0 2 [3, 7, 10, 13]), 1), (.pos (.sees 0 5 [6, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0210_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [9352], [6720]]

/-- The masks are those of the entries. -/
theorem base2_0210_leafM_ok : base2_0210_leafM = base2_0210_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0210_plainE : base2_0210.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0210_inj : Function.Injective base2_0210.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0210_ok : Leaf.okPart base2_0210 [] base2_0210_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0210_chunk0 : Leaf.unkPartM base2_0210_leaf base2_0210_leafM (List.take 32 base2_0210_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0210_chunk1 : Leaf.unkPartM base2_0210_leaf base2_0210_leafM (List.take 32 (List.drop 32 base2_0210_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0210_chunk2 : Leaf.unkPartM base2_0210_leaf base2_0210_leafM (List.take 32 (List.drop 64 base2_0210_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0210_chunk3 : Leaf.unkPartM base2_0210_leaf base2_0210_leafM (List.take 32 (List.drop 96 base2_0210_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0210_chunk4 : Leaf.unkPartM base2_0210_leaf base2_0210_leafM (List.take 32 (List.drop 128 base2_0210_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0210_rest : Leaf.restPart base2_0210 base2_0210_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0210_checked : Leaf.check base2_0210 [] base2_0210_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0210) (ok := base2_0210_leaf) (chunks := [(List.take 32 base2_0210_U), (List.take 32 (List.drop 32 base2_0210_U)), (List.take 32 (List.drop 64 base2_0210_U)), (List.take 32 (List.drop 96 base2_0210_U)), (List.take 32 (List.drop 128 base2_0210_U))]) base2_0210_ok rfl ?_ base2_0210_leafM_ok ?_ base2_0210_rest
  · rw [base2_0210_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0210_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0210_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0210_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0210_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0210_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 211. A private group that is empty is not listed. -/
def base2_0211 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 5}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {1, 2, 4}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0211_nz : NeZero base2_0211.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0211_U : List (Fin base2_0211.n × Fin base2_0211.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (14 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (12 : Fin 15))]

theorem base2_0211_unknowns : base2_0211.unknownList = base2_0211_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0211_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 5), (.pos (.cap 1), 1),
    (.pos (.cap 2), 1), (.pos (.cap 3), 1), (.pos (.cap 4), 2),
    (.pos (.cap 5), 1), (.pos (.cap 6), 2), (.pos (.cap 9), 1),
    (.pos (.cap 10), 1), (.pos (.cap 12), 1), (.pos (.cap 13), 1),
    (.pos (.paircap 7 11), 1), (.pos (.paircap 8 14), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.floor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {0, 3} [0, 1, 4, 8]), 2), (.pos (.floor {3, 4} [0, 4, 5, 11]), 1),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 12]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 12]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12, 13]), 1),
    (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 9, 10, 13, 14]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 3),
    (.pos (.contact 0 3), 1), (.pos (.pair 1 2 (none : Option (Fin 15))), 1), (.pos (.nosilent 0 7 1 3), 2),
    (.pos (.nosilent 0 8 1 4), 2), (.pos (.pair 1 5 (none : Option (Fin 15))), 1), (.pos (.pair 2 4 (none : Option (Fin 15))), 1),
    (.pos (.sees 0 2 [3, 7, 10, 14]), 1), (.pos (.sees 0 4 [5, 11, 13, 14]), 1), (.pos (.sees 0 5 [6, 9, 10, 12, 13]), 2),
    (.pos (.sees 1 5 [6, 9, 10, 12, 13]), 1), (.pos (.sees 4 2 [3, 7, 10, 14]), 1), (.pos (.sees 6 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0211_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [33], [139], [275], [2097], [4693], [5209], [14449], [26221], [], [], [], [], [], [], [], [], [17544], [26656], [13888], [13888], [17544], [386]]

/-- The masks are those of the entries. -/
theorem base2_0211_leafM_ok : base2_0211_leafM = base2_0211_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0211_plainE : base2_0211.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0211_inj : Function.Injective base2_0211.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0211_ok : Leaf.okPart base2_0211 [] base2_0211_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0211_chunk0 : Leaf.unkPartM base2_0211_leaf base2_0211_leafM (List.take 32 base2_0211_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0211_chunk1 : Leaf.unkPartM base2_0211_leaf base2_0211_leafM (List.take 32 (List.drop 32 base2_0211_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0211_chunk2 : Leaf.unkPartM base2_0211_leaf base2_0211_leafM (List.take 32 (List.drop 64 base2_0211_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0211_chunk3 : Leaf.unkPartM base2_0211_leaf base2_0211_leafM (List.take 32 (List.drop 96 base2_0211_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0211_chunk4 : Leaf.unkPartM base2_0211_leaf base2_0211_leafM (List.take 32 (List.drop 128 base2_0211_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0211_rest : Leaf.restPart base2_0211 base2_0211_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0211_checked : Leaf.check base2_0211 [] base2_0211_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0211) (ok := base2_0211_leaf) (chunks := [(List.take 32 base2_0211_U), (List.take 32 (List.drop 32 base2_0211_U)), (List.take 32 (List.drop 64 base2_0211_U)), (List.take 32 (List.drop 96 base2_0211_U)), (List.take 32 (List.drop 128 base2_0211_U))]) base2_0211_ok rfl ?_ base2_0211_leafM_ok ?_ base2_0211_rest
  · rw [base2_0211_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0211_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0211_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0211_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0211_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0211_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 212. A private group that is empty is not listed. -/
def base2_0212 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 4}, {2, 3}, {3, 5}, {4, 5}, {1, 2, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0212_nz : NeZero base2_0212.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0212_U : List (Fin base2_0212.n × Fin base2_0212.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base2_0212_unknowns : base2_0212.unknownList = base2_0212_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0212_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 1), (.pos (.floor {0, 2} [0, 1, 3, 7]), 1),
    (.pos (.floor {0, 3} [0, 1, 4, 8]), 1), (.pos (.floor {1, 4} [0, 2, 5, 9]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 8, 10]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 2), (.pos (.contact 0 5), 1), (.pos (.pair 1 2 (none : Option (Fin 14))), 1),
    (.pos (.nosilent 0 8 1 4), 1), (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.nosilent 0 9 2 5), 2),
    (.pos (.pair 3 5 (none : Option (Fin 14))), 1), (.pos (.sees 0 2 [3, 7, 10, 13]), 1), (.pos (.sees 0 5 [6, 11, 12, 13]), 2),
    (.pos (.sees 1 5 [6, 11, 12, 13]), 1), (.pos (.sees 3 1 [2, 9, 13]), 1), (.pos (.sees 3 5 [6, 11, 12, 13]), 1),
    (.pos (.sees 4 1 [2, 9, 13]), 1), (.pos (.sees 5 0 [1, 7, 8]), 1), (.pos (.sees 13 4 [5, 9, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0212_leafM : List (List ℕ) :=
  [[], [], [], [], [], [139], [275], [549], [1435], [1081], [6257], [], [], [], [], [], [], [], [], [9352], [14400], [14400], [8708], [14400], [8708], [386], [4640]]

/-- The masks are those of the entries. -/
theorem base2_0212_leafM_ok : base2_0212_leafM = base2_0212_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0212_plainE : base2_0212.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0212_inj : Function.Injective base2_0212.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0212_ok : Leaf.okPart base2_0212 [] base2_0212_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0212_chunk0 : Leaf.unkPartM base2_0212_leaf base2_0212_leafM (List.take 32 base2_0212_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0212_chunk1 : Leaf.unkPartM base2_0212_leaf base2_0212_leafM (List.take 32 (List.drop 32 base2_0212_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0212_chunk2 : Leaf.unkPartM base2_0212_leaf base2_0212_leafM (List.take 32 (List.drop 64 base2_0212_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0212_chunk3 : Leaf.unkPartM base2_0212_leaf base2_0212_leafM (List.take 32 (List.drop 96 base2_0212_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0212_chunk4 : Leaf.unkPartM base2_0212_leaf base2_0212_leafM (List.take 32 (List.drop 128 base2_0212_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0212_rest : Leaf.restPart base2_0212 base2_0212_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0212_checked : Leaf.check base2_0212 [] base2_0212_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0212) (ok := base2_0212_leaf) (chunks := [(List.take 32 base2_0212_U), (List.take 32 (List.drop 32 base2_0212_U)), (List.take 32 (List.drop 64 base2_0212_U)), (List.take 32 (List.drop 96 base2_0212_U)), (List.take 32 (List.drop 128 base2_0212_U))]) base2_0212_ok rfl ?_ base2_0212_leafM_ok ?_ base2_0212_rest
  · rw [base2_0212_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0212_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0212_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0212_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0212_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0212_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 213. A private group that is empty is not listed. -/
def base2_0213 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 4}, {2, 4}, {3, 5}, {4, 5}, {1, 2, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0213_nz : NeZero base2_0213.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0213_U : List (Fin base2_0213.n × Fin base2_0213.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base2_0213_unknowns : base2_0213.unknownList = base2_0213_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0213_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.floor {0, 3} [0, 1, 4, 8]), 1), (.pos (.floor {1, 4} [0, 2, 5, 9]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10]), 1),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.nosilent 0 8 1 4), 1), (.pos (.nosilent 0 9 2 5), 1),
    (.pos (.sees 0 2 [3, 7, 10, 13]), 1), (.pos (.sees 0 5 [6, 11, 12, 13]), 1), (.pos (.sees 4 1 [2, 9, 13]), 1),
    (.pos (.sees 5 0 [1, 7, 8]), 1), (.pos (.sees 13 4 [5, 9, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0213_leafM : List (List ℕ) :=
  [[], [], [], [275], [549], [1081], [6257], [], [], [], [], [], [9352], [14400], [8708], [386], [5664]]

/-- The masks are those of the entries. -/
theorem base2_0213_leafM_ok : base2_0213_leafM = base2_0213_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0213_plainE : base2_0213.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0213_inj : Function.Injective base2_0213.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0213_ok : Leaf.okPart base2_0213 [] base2_0213_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0213_chunk0 : Leaf.unkPartM base2_0213_leaf base2_0213_leafM (List.take 32 base2_0213_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0213_chunk1 : Leaf.unkPartM base2_0213_leaf base2_0213_leafM (List.take 32 (List.drop 32 base2_0213_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0213_chunk2 : Leaf.unkPartM base2_0213_leaf base2_0213_leafM (List.take 32 (List.drop 64 base2_0213_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0213_chunk3 : Leaf.unkPartM base2_0213_leaf base2_0213_leafM (List.take 32 (List.drop 96 base2_0213_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0213_chunk4 : Leaf.unkPartM base2_0213_leaf base2_0213_leafM (List.take 32 (List.drop 128 base2_0213_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0213_rest : Leaf.restPart base2_0213 base2_0213_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0213_checked : Leaf.check base2_0213 [] base2_0213_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0213) (ok := base2_0213_leaf) (chunks := [(List.take 32 base2_0213_U), (List.take 32 (List.drop 32 base2_0213_U)), (List.take 32 (List.drop 64 base2_0213_U)), (List.take 32 (List.drop 96 base2_0213_U)), (List.take 32 (List.drop 128 base2_0213_U))]) base2_0213_ok rfl ?_ base2_0213_leafM_ok ?_ base2_0213_rest
  · rw [base2_0213_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0213_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0213_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0213_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0213_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0213_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 214. A private group that is empty is not listed. -/
def base2_0214 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {1, 2, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0214_nz : NeZero base2_0214.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0214_U : List (Fin base2_0214.n × Fin base2_0214.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base2_0214_unknowns : base2_0214.unknownList = base2_0214_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0214_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 5), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.floor {1, 4} [0, 2, 5, 9]), 1), (.pos (.floor {2, 4} [0, 3, 5]), 1), (.pos (.floor {3, 4} [0, 4, 5, 11]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1), (.pos (.contact 0 4), 1),
    (.pos (.nosilent 0 7 1 3), 2), (.pos (.nosilent 0 8 1 4), 2), (.pos (.nosilent 0 9 2 5), 1),
    (.pos (.sees 0 5 [6, 10, 12, 13, 14]), 2), (.pos (.sees 5 0 [1, 7, 8]), 1), (.pos (.sees 5 5 [6, 10, 12, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0214_leafM : List (List ℕ) :=
  [[], [], [9], [549], [41], [2097], [], [], [], [], [], [], [29760], [386], [29760]]

/-- The masks are those of the entries. -/
theorem base2_0214_leafM_ok : base2_0214_leafM = base2_0214_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0214_plainE : base2_0214.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0214_inj : Function.Injective base2_0214.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0214_ok : Leaf.okPart base2_0214 [] base2_0214_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0214_chunk0 : Leaf.unkPartM base2_0214_leaf base2_0214_leafM (List.take 32 base2_0214_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0214_chunk1 : Leaf.unkPartM base2_0214_leaf base2_0214_leafM (List.take 32 (List.drop 32 base2_0214_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0214_chunk2 : Leaf.unkPartM base2_0214_leaf base2_0214_leafM (List.take 32 (List.drop 64 base2_0214_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0214_chunk3 : Leaf.unkPartM base2_0214_leaf base2_0214_leafM (List.take 32 (List.drop 96 base2_0214_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0214_chunk4 : Leaf.unkPartM base2_0214_leaf base2_0214_leafM (List.take 32 (List.drop 128 base2_0214_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0214_rest : Leaf.restPart base2_0214 base2_0214_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0214_checked : Leaf.check base2_0214 [] base2_0214_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0214) (ok := base2_0214_leaf) (chunks := [(List.take 32 base2_0214_U), (List.take 32 (List.drop 32 base2_0214_U)), (List.take 32 (List.drop 64 base2_0214_U)), (List.take 32 (List.drop 96 base2_0214_U)), (List.take 32 (List.drop 128 base2_0214_U))]) base2_0214_ok rfl ?_ base2_0214_leafM_ok ?_ base2_0214_rest
  · rw [base2_0214_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0214_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0214_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0214_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0214_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0214_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 215. A private group that is empty is not listed. -/
def base2_0215 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 5}, {2, 3}, {3, 4}, {4, 5}, {1, 2, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0215_nz : NeZero base2_0215.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0215_U : List (Fin base2_0215.n × Fin base2_0215.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (11 : Fin 14))]

theorem base2_0215_unknowns : base2_0215.unknownList = base2_0215_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0215_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 8), (.pos (.cap 1), 2), (.pos (.cap 3), 2),
    (.pos (.cap 4), 5), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.cap 8), 1), (.pos (.cap 10), 1), (.pos (.floor {0, 2} [0, 1, 3, 7]), 1),
    (.pos (.floor {0, 3} [0, 1, 4, 8]), 2), (.pos (.floor {2, 3} [0, 3, 4, 10]), 1), (.pos (.floor {3, 4} [0, 4, 5, 11]), 2),
    (.pos (.floor {4, 5} [0, 5, 6, 12]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 8, 10]), 3), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 8, 11]), 2),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 11]), 2), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12]), 1), (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 9, 10, 13]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 7), (.pos (.contact 0 5), 1),
    (.pos (.pair 1 2 (none : Option (Fin 14))), 2), (.pos (.nosilent 0 7 1 3), 3), (.pos (.nosilent 0 8 1 4), 2),
    (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.pair 2 3 (none : Option (Fin 14))), 1), (.pos (.pair 2 4 (none : Option (Fin 14))), 4),
    (.pos (.sees 0 2 [3, 7, 10, 13]), 1), (.pos (.sees 0 5 [6, 9, 12, 13]), 6), (.pos (.sees 1 5 [6, 9, 12, 13]), 2),
    (.pos (.sees 3 5 [6, 9, 12, 13]), 1), (.pos (.sees 4 5 [6, 9, 12, 13]), 4), (.pos (.sees 5 1 [2, 9, 13]), 1),
    (.pos (.sees 6 0 [1, 7, 8]), 1), (.pos (.sees 6 3 [4, 8, 10, 11]), 1), (.pos (.sees 8 1 [2, 9, 13]), 1),
    (.pos (.sees 12 3 [4, 8, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0215_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [139], [275], [1049], [2097], [4193], [1435], [2355], [3129], [4201], [9821], [], [], [], [], [], [], [], [], [], [9352], [12864], [12864], [12864], [12864], [8708], [386], [3344], [8708], [3344]]

/-- The masks are those of the entries. -/
theorem base2_0215_leafM_ok : base2_0215_leafM = base2_0215_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0215_plainE : base2_0215.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0215_inj : Function.Injective base2_0215.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0215_ok : Leaf.okPart base2_0215 [] base2_0215_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0215_chunk0 : Leaf.unkPartM base2_0215_leaf base2_0215_leafM (List.take 32 base2_0215_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0215_chunk1 : Leaf.unkPartM base2_0215_leaf base2_0215_leafM (List.take 32 (List.drop 32 base2_0215_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0215_chunk2 : Leaf.unkPartM base2_0215_leaf base2_0215_leafM (List.take 32 (List.drop 64 base2_0215_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0215_chunk3 : Leaf.unkPartM base2_0215_leaf base2_0215_leafM (List.take 32 (List.drop 96 base2_0215_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0215_chunk4 : Leaf.unkPartM base2_0215_leaf base2_0215_leafM (List.take 32 (List.drop 128 base2_0215_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0215_rest : Leaf.restPart base2_0215 base2_0215_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0215_checked : Leaf.check base2_0215 [] base2_0215_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0215) (ok := base2_0215_leaf) (chunks := [(List.take 32 base2_0215_U), (List.take 32 (List.drop 32 base2_0215_U)), (List.take 32 (List.drop 64 base2_0215_U)), (List.take 32 (List.drop 96 base2_0215_U)), (List.take 32 (List.drop 128 base2_0215_U))]) base2_0215_ok rfl ?_ base2_0215_leafM_ok ?_ base2_0215_rest
  · rw [base2_0215_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0215_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0215_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0215_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0215_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0215_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 216. A private group that is empty is not listed. -/
def base2_0216 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 5}, {2, 4}, {3, 4}, {3, 5}, {4, 5}, {1, 2, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0216_nz : NeZero base2_0216.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0216_U : List (Fin base2_0216.n × Fin base2_0216.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base2_0216_unknowns : base2_0216.unknownList = base2_0216_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0216_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 1), 1), (.pos (.cap 5), 1),
    (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7, 10]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 8, 11]), 1), (.pos (.contact 0 2), 1),
    (.pos (.pair 1 2 (none : Option (Fin 15))), 1), (.pos (.pair 2 5 (none : Option (Fin 15))), 1), (.pos (.sees 0 5 [6, 9, 12, 13, 14]), 1),
    (.pos (.sees 1 5 [6, 9, 12, 13, 14]), 1), (.pos (.sees 5 5 [6, 9, 12, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0216_leafM : List (List ℕ) :=
  [[], [], [], [1195], [2355], [], [], [], [29248], [29248], [29248]]

/-- The masks are those of the entries. -/
theorem base2_0216_leafM_ok : base2_0216_leafM = base2_0216_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0216_plainE : base2_0216.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0216_inj : Function.Injective base2_0216.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0216_ok : Leaf.okPart base2_0216 [] base2_0216_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0216_chunk0 : Leaf.unkPartM base2_0216_leaf base2_0216_leafM (List.take 32 base2_0216_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0216_chunk1 : Leaf.unkPartM base2_0216_leaf base2_0216_leafM (List.take 32 (List.drop 32 base2_0216_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0216_chunk2 : Leaf.unkPartM base2_0216_leaf base2_0216_leafM (List.take 32 (List.drop 64 base2_0216_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0216_chunk3 : Leaf.unkPartM base2_0216_leaf base2_0216_leafM (List.take 32 (List.drop 96 base2_0216_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0216_chunk4 : Leaf.unkPartM base2_0216_leaf base2_0216_leafM (List.take 32 (List.drop 128 base2_0216_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0216_rest : Leaf.restPart base2_0216 base2_0216_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0216_checked : Leaf.check base2_0216 [] base2_0216_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0216) (ok := base2_0216_leaf) (chunks := [(List.take 32 base2_0216_U), (List.take 32 (List.drop 32 base2_0216_U)), (List.take 32 (List.drop 64 base2_0216_U)), (List.take 32 (List.drop 96 base2_0216_U)), (List.take 32 (List.drop 128 base2_0216_U))]) base2_0216_ok rfl ?_ base2_0216_leafM_ok ?_ base2_0216_rest
  · rw [base2_0216_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0216_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0216_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0216_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0216_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0216_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 217. A private group that is empty is not listed. -/
def base2_0217 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 5}, {2, 5}, {3, 4}, {4, 5}, {1, 2, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0217_nz : NeZero base2_0217.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0217_U : List (Fin base2_0217.n × Fin base2_0217.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (11 : Fin 14))]

theorem base2_0217_unknowns : base2_0217.unknownList = base2_0217_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0217_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 4), 1), (.pos (.floor {0, 3} [0, 1, 4, 8]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 11]), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 2 4 (none : Option (Fin 14))), 1), (.pos (.pair 3 4 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 5 [6, 9, 10, 12, 13]), 1), (.pos (.sees 4 5 [6, 9, 10, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0217_leafM : List (List ℕ) :=
  [[], [], [275], [2097], [], [], [], [], [], [13888], [13888]]

/-- The masks are those of the entries. -/
theorem base2_0217_leafM_ok : base2_0217_leafM = base2_0217_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0217_plainE : base2_0217.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0217_inj : Function.Injective base2_0217.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0217_ok : Leaf.okPart base2_0217 [] base2_0217_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0217_chunk0 : Leaf.unkPartM base2_0217_leaf base2_0217_leafM (List.take 32 base2_0217_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0217_chunk1 : Leaf.unkPartM base2_0217_leaf base2_0217_leafM (List.take 32 (List.drop 32 base2_0217_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0217_chunk2 : Leaf.unkPartM base2_0217_leaf base2_0217_leafM (List.take 32 (List.drop 64 base2_0217_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0217_chunk3 : Leaf.unkPartM base2_0217_leaf base2_0217_leafM (List.take 32 (List.drop 96 base2_0217_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0217_chunk4 : Leaf.unkPartM base2_0217_leaf base2_0217_leafM (List.take 32 (List.drop 128 base2_0217_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0217_rest : Leaf.restPart base2_0217 base2_0217_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0217_checked : Leaf.check base2_0217 [] base2_0217_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0217) (ok := base2_0217_leaf) (chunks := [(List.take 32 base2_0217_U), (List.take 32 (List.drop 32 base2_0217_U)), (List.take 32 (List.drop 64 base2_0217_U)), (List.take 32 (List.drop 96 base2_0217_U)), (List.take 32 (List.drop 128 base2_0217_U))]) base2_0217_ok rfl ?_ base2_0217_leafM_ok ?_ base2_0217_rest
  · rw [base2_0217_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0217_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0217_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0217_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0217_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0217_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 218. A private group that is empty is not listed. -/
def base2_0218 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 4}, {1, 5}, {2, 3}, {4, 5}, {2, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0218_nz : NeZero base2_0218.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0218_U : List (Fin base2_0218.n × Fin base2_0218.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base2_0218_unknowns : base2_0218.unknownList = base2_0218_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0218_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 6), (.pos (.cap 1), 2), (.pos (.cap 3), 2),
    (.pos (.cap 4), 2), (.pos (.floor {0, 2} [0, 1, 3, 7]), 2), (.pos (.floor {0, 3} [0, 1, 4, 8]), 2),
    (.pos (.floor {2, 3} [0, 3, 4, 11]), 2), (.pos (.floor {2, 4} [0, 3, 5]), 2), (.pos (.floor {3, 4} [0, 4, 5]), 2),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 8, 11]), 2), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 6),
    (.pos (.contact 0 5), 2), (.pos (.pair 1 2 (none : Option (Fin 14))), 1), (.pos (.nosilent 0 7 1 3), 2),
    (.pos (.nosilent 0 8 1 4), 2), (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.pair 1 6 (none : Option (Fin 14))), 1),
    (.pos (.pair 2 3 (none : Option (Fin 14))), 2), (.pos (.pair 2 4 (none : Option (Fin 14))), 2), (.pos (.nosilent 0 9 2 5), 6),
    (.pos (.sees 0 5 [6, 10, 12, 13]), 6), (.pos (.sees 1 1 [2, 9, 10]), 1), (.pos (.sees 1 4 [5, 9, 12]), 1),
    (.pos (.sees 1 5 [6, 10, 12, 13]), 1), (.pos (.sees 3 5 [6, 10, 12, 13]), 2), (.pos (.sees 4 5 [6, 10, 12, 13]), 2),
    (.pos (.sees 13 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0218_leafM : List (List ℕ) :=
  [[], [], [], [], [139], [275], [2073], [41], [49], [2459], [], [], [], [], [], [], [], [], [], [], [], [13376], [1540], [4640], [13376], [13376], [13376], [386]]

/-- The masks are those of the entries. -/
theorem base2_0218_leafM_ok : base2_0218_leafM = base2_0218_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0218_plainE : base2_0218.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0218_inj : Function.Injective base2_0218.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0218_ok : Leaf.okPart base2_0218 [] base2_0218_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0218_chunk0 : Leaf.unkPartM base2_0218_leaf base2_0218_leafM (List.take 32 base2_0218_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0218_chunk1 : Leaf.unkPartM base2_0218_leaf base2_0218_leafM (List.take 32 (List.drop 32 base2_0218_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0218_chunk2 : Leaf.unkPartM base2_0218_leaf base2_0218_leafM (List.take 32 (List.drop 64 base2_0218_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0218_chunk3 : Leaf.unkPartM base2_0218_leaf base2_0218_leafM (List.take 32 (List.drop 96 base2_0218_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0218_chunk4 : Leaf.unkPartM base2_0218_leaf base2_0218_leafM (List.take 32 (List.drop 128 base2_0218_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0218_rest : Leaf.restPart base2_0218 base2_0218_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0218_checked : Leaf.check base2_0218 [] base2_0218_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0218) (ok := base2_0218_leaf) (chunks := [(List.take 32 base2_0218_U), (List.take 32 (List.drop 32 base2_0218_U)), (List.take 32 (List.drop 64 base2_0218_U)), (List.take 32 (List.drop 96 base2_0218_U)), (List.take 32 (List.drop 128 base2_0218_U))]) base2_0218_ok rfl ?_ base2_0218_leafM_ok ?_ base2_0218_rest
  · rw [base2_0218_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0218_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0218_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0218_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0218_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0218_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 219. A private group that is empty is not listed. -/
def base2_0219 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 3}, {1, 4}, {1, 5}, {2, 3}, {3, 5}, {4, 5}, {2, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0219_nz : NeZero base2_0219.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0219_U : List (Fin base2_0219.n × Fin base2_0219.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (8 : Fin 15))]

theorem base2_0219_unknowns : base2_0219.unknownList = base2_0219_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0219_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.floor {0, 2} [0, 1, 3, 7]), 1), (.pos (.floor {0, 3} [0, 1, 4, 8]), 1),
    (.pos (.floor {2, 3} [0, 3, 4, 11]), 1), (.pos (.floor {2, 4} [0, 3, 5]), 1), (.pos (.floor {3, 4} [0, 4, 5]), 1),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 8, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 3),
    (.pos (.contact 0 5), 1), (.pos (.pair 1 2 (none : Option (Fin 15))), 1), (.pos (.nosilent 0 7 1 3), 1),
    (.pos (.nosilent 0 8 1 4), 1), (.pos (.pair 1 5 (none : Option (Fin 15))), 1), (.pos (.pair 2 3 (none : Option (Fin 15))), 1),
    (.pos (.pair 2 4 (none : Option (Fin 15))), 1), (.pos (.nosilent 0 9 2 5), 3), (.pos (.sees 0 5 [6, 10, 12, 13, 14]), 3),
    (.pos (.sees 1 5 [6, 10, 12, 13, 14]), 1), (.pos (.sees 3 5 [6, 10, 12, 13, 14]), 1), (.pos (.sees 4 5 [6, 10, 12, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0219_leafM : List (List ℕ) :=
  [[], [], [], [], [139], [275], [2073], [41], [49], [2459], [], [], [], [], [], [], [], [], [], [], [29760], [29760], [29760], [29760]]

/-- The masks are those of the entries. -/
theorem base2_0219_leafM_ok : base2_0219_leafM = base2_0219_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0219_plainE : base2_0219.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0219_inj : Function.Injective base2_0219.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0219_ok : Leaf.okPart base2_0219 [] base2_0219_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0219_chunk0 : Leaf.unkPartM base2_0219_leaf base2_0219_leafM (List.take 32 base2_0219_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0219_chunk1 : Leaf.unkPartM base2_0219_leaf base2_0219_leafM (List.take 32 (List.drop 32 base2_0219_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0219_chunk2 : Leaf.unkPartM base2_0219_leaf base2_0219_leafM (List.take 32 (List.drop 64 base2_0219_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0219_chunk3 : Leaf.unkPartM base2_0219_leaf base2_0219_leafM (List.take 32 (List.drop 96 base2_0219_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0219_chunk4 : Leaf.unkPartM base2_0219_leaf base2_0219_leafM (List.take 32 (List.drop 128 base2_0219_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0219_rest : Leaf.restPart base2_0219 base2_0219_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0219_checked : Leaf.check base2_0219 [] base2_0219_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0219) (ok := base2_0219_leaf) (chunks := [(List.take 32 base2_0219_U), (List.take 32 (List.drop 32 base2_0219_U)), (List.take 32 (List.drop 64 base2_0219_U)), (List.take 32 (List.drop 96 base2_0219_U)), (List.take 32 (List.drop 128 base2_0219_U))]) base2_0219_ok rfl ?_ base2_0219_leafM_ok ?_ base2_0219_rest
  · rw [base2_0219_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0219_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0219_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0219_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0219_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0219_chunk4

end Erdos151
