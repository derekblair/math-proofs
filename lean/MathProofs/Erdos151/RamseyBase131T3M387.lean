import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 7740 to 7759 of the count triple (7, 19, 37) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 7740. A private group that is empty is not listed. -/
def base3_7740 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 5}, {2, 3}, {2, 5}, {4, 5}, {0, 1, 5}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_7740_nz : NeZero base3_7740.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_7740_U : List (Fin base3_7740.n × Fin base3_7740.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base3_7740_unknowns : base3_7740.unknownList = base3_7740_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_7740_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.floor {0, 3} [0, 1, 4, 7]), 1), (.pos (.floor {2, 3} [0, 3, 4, 9]), 1), (.pos (.floor {3, 4} [0, 4, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.pair 2 4 (none : Option (Fin 14))), 1), (.pos (.nosilent 0 9 3 4), 1),
    (.pos (.sees 0 5 [6, 8, 10, 11, 12]), 2), (.pos (.sees 4 5 [6, 8, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_7740_leafM : List (List ℕ) :=
  [[], [], [33], [147], [537], [49], [], [], [], [], [], [], [7488], [7488]]

/-- The masks are those of the entries. -/
theorem base3_7740_leafM_ok : base3_7740_leafM = base3_7740_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_7740_plainE : base3_7740.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_7740_inj : Function.Injective base3_7740.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_7740_ok : Leaf.okPart base3_7740 [] base3_7740_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_7740_chunk0 : Leaf.unkPartM base3_7740_leaf base3_7740_leafM (List.take 32 base3_7740_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_7740_chunk1 : Leaf.unkPartM base3_7740_leaf base3_7740_leafM (List.take 32 (List.drop 32 base3_7740_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_7740_chunk2 : Leaf.unkPartM base3_7740_leaf base3_7740_leafM (List.take 32 (List.drop 64 base3_7740_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_7740_chunk3 : Leaf.unkPartM base3_7740_leaf base3_7740_leafM (List.take 32 (List.drop 96 base3_7740_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_7740_rest : Leaf.restPart base3_7740 base3_7740_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_7740_checked : Leaf.check base3_7740 [] base3_7740_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_7740) (ok := base3_7740_leaf) (chunks := [(List.take 32 base3_7740_U), (List.take 32 (List.drop 32 base3_7740_U)), (List.take 32 (List.drop 64 base3_7740_U)), (List.take 32 (List.drop 96 base3_7740_U))]) base3_7740_ok rfl ?_ base3_7740_leafM_ok ?_ base3_7740_rest
  · rw [base3_7740_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7740_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7740_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7740_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_7740_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 7741. A private group that is empty is not listed. -/
def base3_7741 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 5}, {2, 3}, {3, 5}, {4, 5}, {0, 1, 5}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_7741_nz : NeZero base3_7741.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_7741_U : List (Fin base3_7741.n × Fin base3_7741.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base3_7741_unknowns : base3_7741.unknownList = base3_7741_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_7741_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.floor {0, 3} [0, 1, 4, 7]), 1), (.pos (.floor {2, 3} [0, 3, 4, 9]), 1), (.pos (.floor {3, 4} [0, 4, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.pair 2 4 (none : Option (Fin 14))), 1), (.pos (.nosilent 0 9 3 4), 1),
    (.pos (.sees 0 5 [6, 8, 10, 11, 12]), 2), (.pos (.sees 4 5 [6, 8, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_7741_leafM : List (List ℕ) :=
  [[], [], [33], [147], [537], [49], [], [], [], [], [], [], [7488], [7488]]

/-- The masks are those of the entries. -/
theorem base3_7741_leafM_ok : base3_7741_leafM = base3_7741_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_7741_plainE : base3_7741.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_7741_inj : Function.Injective base3_7741.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_7741_ok : Leaf.okPart base3_7741 [] base3_7741_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_7741_chunk0 : Leaf.unkPartM base3_7741_leaf base3_7741_leafM (List.take 32 base3_7741_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_7741_chunk1 : Leaf.unkPartM base3_7741_leaf base3_7741_leafM (List.take 32 (List.drop 32 base3_7741_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_7741_chunk2 : Leaf.unkPartM base3_7741_leaf base3_7741_leafM (List.take 32 (List.drop 64 base3_7741_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_7741_chunk3 : Leaf.unkPartM base3_7741_leaf base3_7741_leafM (List.take 32 (List.drop 96 base3_7741_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_7741_rest : Leaf.restPart base3_7741 base3_7741_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_7741_checked : Leaf.check base3_7741 [] base3_7741_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_7741) (ok := base3_7741_leaf) (chunks := [(List.take 32 base3_7741_U), (List.take 32 (List.drop 32 base3_7741_U)), (List.take 32 (List.drop 64 base3_7741_U)), (List.take 32 (List.drop 96 base3_7741_U))]) base3_7741_ok rfl ?_ base3_7741_leafM_ok ?_ base3_7741_rest
  · rw [base3_7741_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7741_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7741_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7741_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_7741_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 7742. A private group that is empty is not listed. -/
def base3_7742 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 5}, {2, 3}, {4, 5}, {0, 1, 5}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 3, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_7742_nz : NeZero base3_7742.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_7742_U : List (Fin base3_7742.n × Fin base3_7742.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base3_7742_unknowns : base3_7742.unknownList = base3_7742_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_7742_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.nosilent 0 9 3 4), 1), (.pos (.sees 0 5 [6, 8, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_7742_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [], [3392]]

/-- The masks are those of the entries. -/
theorem base3_7742_leafM_ok : base3_7742_leafM = base3_7742_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_7742_plainE : base3_7742.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_7742_inj : Function.Injective base3_7742.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_7742_ok : Leaf.okPart base3_7742 [] base3_7742_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_7742_chunk0 : Leaf.unkPartM base3_7742_leaf base3_7742_leafM (List.take 32 base3_7742_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_7742_chunk1 : Leaf.unkPartM base3_7742_leaf base3_7742_leafM (List.take 32 (List.drop 32 base3_7742_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_7742_chunk2 : Leaf.unkPartM base3_7742_leaf base3_7742_leafM (List.take 32 (List.drop 64 base3_7742_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_7742_chunk3 : Leaf.unkPartM base3_7742_leaf base3_7742_leafM (List.take 32 (List.drop 96 base3_7742_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_7742_rest : Leaf.restPart base3_7742 base3_7742_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_7742_checked : Leaf.check base3_7742 [] base3_7742_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_7742) (ok := base3_7742_leaf) (chunks := [(List.take 32 base3_7742_U), (List.take 32 (List.drop 32 base3_7742_U)), (List.take 32 (List.drop 64 base3_7742_U)), (List.take 32 (List.drop 96 base3_7742_U))]) base3_7742_ok rfl ?_ base3_7742_leafM_ok ?_ base3_7742_rest
  · rw [base3_7742_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7742_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7742_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7742_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_7742_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 7743. A private group that is empty is not listed. -/
def base3_7743 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 5}, {2, 4}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 5}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_7743_nz : NeZero base3_7743.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_7743_U : List (Fin base3_7743.n × Fin base3_7743.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (8 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (7 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (14 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (13 : Fin 15))]

theorem base3_7743_unknowns : base3_7743.unknownList = base3_7743_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_7743_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.nosilent 0 9 3 5), 1), (.pos (.sees 0 5 [6, 8, 10, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_7743_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [], [15680]]

/-- The masks are those of the entries. -/
theorem base3_7743_leafM_ok : base3_7743_leafM = base3_7743_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_7743_plainE : base3_7743.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_7743_inj : Function.Injective base3_7743.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_7743_ok : Leaf.okPart base3_7743 [] base3_7743_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_7743_chunk0 : Leaf.unkPartM base3_7743_leaf base3_7743_leafM (List.take 32 base3_7743_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_7743_chunk1 : Leaf.unkPartM base3_7743_leaf base3_7743_leafM (List.take 32 (List.drop 32 base3_7743_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_7743_chunk2 : Leaf.unkPartM base3_7743_leaf base3_7743_leafM (List.take 32 (List.drop 64 base3_7743_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_7743_chunk3 : Leaf.unkPartM base3_7743_leaf base3_7743_leafM (List.take 32 (List.drop 96 base3_7743_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_7743_chunk4 : Leaf.unkPartM base3_7743_leaf base3_7743_leafM (List.take 32 (List.drop 128 base3_7743_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_7743_rest : Leaf.restPart base3_7743 base3_7743_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_7743_checked : Leaf.check base3_7743 [] base3_7743_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_7743) (ok := base3_7743_leaf) (chunks := [(List.take 32 base3_7743_U), (List.take 32 (List.drop 32 base3_7743_U)), (List.take 32 (List.drop 64 base3_7743_U)), (List.take 32 (List.drop 96 base3_7743_U)), (List.take 32 (List.drop 128 base3_7743_U))]) base3_7743_ok rfl ?_ base3_7743_leafM_ok ?_ base3_7743_rest
  · rw [base3_7743_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7743_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7743_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7743_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7743_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_7743_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 7744. A private group that is empty is not listed. -/
def base3_7744 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 5}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 5}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_7744_nz : NeZero base3_7744.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_7744_U : List (Fin base3_7744.n × Fin base3_7744.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base3_7744_unknowns : base3_7744.unknownList = base3_7744_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_7744_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.nosilent 0 9 3 5), 1), (.pos (.sees 0 5 [6, 8, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_7744_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [], [7488]]

/-- The masks are those of the entries. -/
theorem base3_7744_leafM_ok : base3_7744_leafM = base3_7744_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_7744_plainE : base3_7744.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_7744_inj : Function.Injective base3_7744.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_7744_ok : Leaf.okPart base3_7744 [] base3_7744_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_7744_chunk0 : Leaf.unkPartM base3_7744_leaf base3_7744_leafM (List.take 32 base3_7744_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_7744_chunk1 : Leaf.unkPartM base3_7744_leaf base3_7744_leafM (List.take 32 (List.drop 32 base3_7744_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_7744_chunk2 : Leaf.unkPartM base3_7744_leaf base3_7744_leafM (List.take 32 (List.drop 64 base3_7744_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_7744_chunk3 : Leaf.unkPartM base3_7744_leaf base3_7744_leafM (List.take 32 (List.drop 96 base3_7744_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_7744_rest : Leaf.restPart base3_7744 base3_7744_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_7744_checked : Leaf.check base3_7744 [] base3_7744_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_7744) (ok := base3_7744_leaf) (chunks := [(List.take 32 base3_7744_U), (List.take 32 (List.drop 32 base3_7744_U)), (List.take 32 (List.drop 64 base3_7744_U)), (List.take 32 (List.drop 96 base3_7744_U))]) base3_7744_ok rfl ?_ base3_7744_leafM_ok ?_ base3_7744_rest
  · rw [base3_7744_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7744_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7744_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7744_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_7744_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 7745. A private group that is empty is not listed. -/
def base3_7745 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 5}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 5}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_7745_nz : NeZero base3_7745.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_7745_U : List (Fin base3_7745.n × Fin base3_7745.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base3_7745_unknowns : base3_7745.unknownList = base3_7745_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_7745_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.nosilent 0 9 3 5), 1), (.pos (.sees 0 5 [6, 8, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_7745_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [], [7488]]

/-- The masks are those of the entries. -/
theorem base3_7745_leafM_ok : base3_7745_leafM = base3_7745_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_7745_plainE : base3_7745.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_7745_inj : Function.Injective base3_7745.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_7745_ok : Leaf.okPart base3_7745 [] base3_7745_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_7745_chunk0 : Leaf.unkPartM base3_7745_leaf base3_7745_leafM (List.take 32 base3_7745_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_7745_chunk1 : Leaf.unkPartM base3_7745_leaf base3_7745_leafM (List.take 32 (List.drop 32 base3_7745_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_7745_chunk2 : Leaf.unkPartM base3_7745_leaf base3_7745_leafM (List.take 32 (List.drop 64 base3_7745_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_7745_chunk3 : Leaf.unkPartM base3_7745_leaf base3_7745_leafM (List.take 32 (List.drop 96 base3_7745_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_7745_rest : Leaf.restPart base3_7745 base3_7745_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_7745_checked : Leaf.check base3_7745 [] base3_7745_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_7745) (ok := base3_7745_leaf) (chunks := [(List.take 32 base3_7745_U), (List.take 32 (List.drop 32 base3_7745_U)), (List.take 32 (List.drop 64 base3_7745_U)), (List.take 32 (List.drop 96 base3_7745_U))]) base3_7745_ok rfl ?_ base3_7745_leafM_ok ?_ base3_7745_rest
  · rw [base3_7745_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7745_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7745_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7745_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_7745_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 7746. A private group that is empty is not listed. -/
def base3_7746 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 5}, {2, 5}, {3, 4}, {4, 5}, {0, 1, 5}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 2, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_7746_nz : NeZero base3_7746.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_7746_U : List (Fin base3_7746.n × Fin base3_7746.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base3_7746_unknowns : base3_7746.unknownList = base3_7746_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_7746_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 4), 1), (.pos (.floor {0, 3} [0, 1, 4, 7]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 10]), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.pair 2 4 (none : Option (Fin 14))), 1), (.pos (.pair 3 4 (none : Option (Fin 14))), 1), (.pos (.sees 0 5 [6, 8, 9, 11, 12]), 1),
    (.pos (.sees 4 5 [6, 8, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_7746_leafM : List (List ℕ) :=
  [[], [], [147], [1073], [], [], [], [], [6976], [6976]]

/-- The masks are those of the entries. -/
theorem base3_7746_leafM_ok : base3_7746_leafM = base3_7746_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_7746_plainE : base3_7746.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_7746_inj : Function.Injective base3_7746.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_7746_ok : Leaf.okPart base3_7746 [] base3_7746_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_7746_chunk0 : Leaf.unkPartM base3_7746_leaf base3_7746_leafM (List.take 32 base3_7746_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_7746_chunk1 : Leaf.unkPartM base3_7746_leaf base3_7746_leafM (List.take 32 (List.drop 32 base3_7746_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_7746_chunk2 : Leaf.unkPartM base3_7746_leaf base3_7746_leafM (List.take 32 (List.drop 64 base3_7746_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_7746_chunk3 : Leaf.unkPartM base3_7746_leaf base3_7746_leafM (List.take 32 (List.drop 96 base3_7746_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_7746_rest : Leaf.restPart base3_7746 base3_7746_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_7746_checked : Leaf.check base3_7746 [] base3_7746_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_7746) (ok := base3_7746_leaf) (chunks := [(List.take 32 base3_7746_U), (List.take 32 (List.drop 32 base3_7746_U)), (List.take 32 (List.drop 64 base3_7746_U)), (List.take 32 (List.drop 96 base3_7746_U))]) base3_7746_ok rfl ?_ base3_7746_leafM_ok ?_ base3_7746_rest
  · rw [base3_7746_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7746_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7746_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7746_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_7746_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 7747. A private group that is empty is not listed. -/
def base3_7747 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 5}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 5}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_7747_nz : NeZero base3_7747.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_7747_U : List (Fin base3_7747.n × Fin base3_7747.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (8 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (7 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (14 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (13 : Fin 15))]

theorem base3_7747_unknowns : base3_7747.unknownList = base3_7747_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_7747_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 4), 1), (.pos (.floor {0, 3} [0, 1, 4, 7]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 10]), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.pair 2 4 (none : Option (Fin 15))), 1), (.pos (.pair 3 4 (none : Option (Fin 15))), 1), (.pos (.sees 0 5 [6, 8, 9, 11, 12, 13]), 1),
    (.pos (.sees 4 5 [6, 8, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_7747_leafM : List (List ℕ) :=
  [[], [], [147], [1073], [], [], [], [], [15168], [15168]]

/-- The masks are those of the entries. -/
theorem base3_7747_leafM_ok : base3_7747_leafM = base3_7747_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_7747_plainE : base3_7747.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_7747_inj : Function.Injective base3_7747.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_7747_ok : Leaf.okPart base3_7747 [] base3_7747_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_7747_chunk0 : Leaf.unkPartM base3_7747_leaf base3_7747_leafM (List.take 32 base3_7747_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_7747_chunk1 : Leaf.unkPartM base3_7747_leaf base3_7747_leafM (List.take 32 (List.drop 32 base3_7747_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_7747_chunk2 : Leaf.unkPartM base3_7747_leaf base3_7747_leafM (List.take 32 (List.drop 64 base3_7747_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_7747_chunk3 : Leaf.unkPartM base3_7747_leaf base3_7747_leafM (List.take 32 (List.drop 96 base3_7747_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_7747_chunk4 : Leaf.unkPartM base3_7747_leaf base3_7747_leafM (List.take 32 (List.drop 128 base3_7747_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_7747_rest : Leaf.restPart base3_7747 base3_7747_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_7747_checked : Leaf.check base3_7747 [] base3_7747_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_7747) (ok := base3_7747_leaf) (chunks := [(List.take 32 base3_7747_U), (List.take 32 (List.drop 32 base3_7747_U)), (List.take 32 (List.drop 64 base3_7747_U)), (List.take 32 (List.drop 96 base3_7747_U)), (List.take 32 (List.drop 128 base3_7747_U))]) base3_7747_ok rfl ?_ base3_7747_leafM_ok ?_ base3_7747_rest
  · rw [base3_7747_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7747_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7747_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7747_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7747_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_7747_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 7748. A private group that is empty is not listed. -/
def base3_7748 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 5}, {2, 5}, {3, 4}, {4, 5}, {0, 1, 5}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_7748_nz : NeZero base3_7748.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_7748_U : List (Fin base3_7748.n × Fin base3_7748.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base3_7748_unknowns : base3_7748.unknownList = base3_7748_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_7748_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.sees 0 3 [4, 7, 10, 13]), 1),
    (.pos (.sees 0 5 [6, 8, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_7748_leafM : List (List ℕ) :=
  [[], [9], [33], [], [], [9360], [6976]]

/-- The masks are those of the entries. -/
theorem base3_7748_leafM_ok : base3_7748_leafM = base3_7748_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_7748_plainE : base3_7748.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_7748_inj : Function.Injective base3_7748.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_7748_ok : Leaf.okPart base3_7748 [] base3_7748_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_7748_chunk0 : Leaf.unkPartM base3_7748_leaf base3_7748_leafM (List.take 32 base3_7748_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_7748_chunk1 : Leaf.unkPartM base3_7748_leaf base3_7748_leafM (List.take 32 (List.drop 32 base3_7748_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_7748_chunk2 : Leaf.unkPartM base3_7748_leaf base3_7748_leafM (List.take 32 (List.drop 64 base3_7748_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_7748_chunk3 : Leaf.unkPartM base3_7748_leaf base3_7748_leafM (List.take 32 (List.drop 96 base3_7748_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_7748_rest : Leaf.restPart base3_7748 base3_7748_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_7748_checked : Leaf.check base3_7748 [] base3_7748_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_7748) (ok := base3_7748_leaf) (chunks := [(List.take 32 base3_7748_U), (List.take 32 (List.drop 32 base3_7748_U)), (List.take 32 (List.drop 64 base3_7748_U)), (List.take 32 (List.drop 96 base3_7748_U))]) base3_7748_ok rfl ?_ base3_7748_leafM_ok ?_ base3_7748_rest
  · rw [base3_7748_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7748_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7748_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7748_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_7748_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 7749. A private group that is empty is not listed. -/
def base3_7749 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 5}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_7749_nz : NeZero base3_7749.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_7749_U : List (Fin base3_7749.n × Fin base3_7749.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base3_7749_unknowns : base3_7749.unknownList = base3_7749_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_7749_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.sees 0 5 [6, 8, 9, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_7749_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [8000]]

/-- The masks are those of the entries. -/
theorem base3_7749_leafM_ok : base3_7749_leafM = base3_7749_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_7749_plainE : base3_7749.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_7749_inj : Function.Injective base3_7749.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_7749_ok : Leaf.okPart base3_7749 [] base3_7749_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_7749_chunk0 : Leaf.unkPartM base3_7749_leaf base3_7749_leafM (List.take 32 base3_7749_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_7749_chunk1 : Leaf.unkPartM base3_7749_leaf base3_7749_leafM (List.take 32 (List.drop 32 base3_7749_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_7749_chunk2 : Leaf.unkPartM base3_7749_leaf base3_7749_leafM (List.take 32 (List.drop 64 base3_7749_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_7749_chunk3 : Leaf.unkPartM base3_7749_leaf base3_7749_leafM (List.take 32 (List.drop 96 base3_7749_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_7749_rest : Leaf.restPart base3_7749 base3_7749_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_7749_checked : Leaf.check base3_7749 [] base3_7749_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_7749) (ok := base3_7749_leaf) (chunks := [(List.take 32 base3_7749_U), (List.take 32 (List.drop 32 base3_7749_U)), (List.take 32 (List.drop 64 base3_7749_U)), (List.take 32 (List.drop 96 base3_7749_U))]) base3_7749_ok rfl ?_ base3_7749_leafM_ok ?_ base3_7749_rest
  · rw [base3_7749_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7749_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7749_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7749_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_7749_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 7750. A private group that is empty is not listed. -/
def base3_7750 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 5}, {1, 5}, {2, 3}, {3, 4}, {4, 5}, {0, 1, 5}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_7750_nz : NeZero base3_7750.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_7750_U : List (Fin base3_7750.n × Fin base3_7750.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base3_7750_unknowns : base3_7750.unknownList = base3_7750_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_7750_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.paircap 5 9), 1), (.pos (.floor {4} [0, 5]), 3), (.pos (.floor {0, 2} [0, 1, 3]), 1),
    (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {1, 3} [0, 2, 4]), 1), (.pos (.floor {2, 3} [0, 3, 4, 9]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 10, 13]), 1), (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 3), 1), (.pos (.pair 1 4 (none : Option (Fin 14))), 1), (.pos (.sees 0 3 [4, 9, 10, 13]), 2),
    (.pos (.sees 0 5 [6, 7, 8, 11, 12]), 4), (.pos (.sees 3 5 [6, 7, 8, 11, 12]), 1), (.pos (.sees 4 5 [6, 7, 8, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_7750_leafM : List (List ℕ) :=
  [[], [], [], [], [33], [11], [13], [21], [537], [9785], [], [], [], [], [9744], [6592], [6592], [6592]]

/-- The masks are those of the entries. -/
theorem base3_7750_leafM_ok : base3_7750_leafM = base3_7750_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_7750_plainE : base3_7750.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_7750_inj : Function.Injective base3_7750.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_7750_ok : Leaf.okPart base3_7750 [] base3_7750_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_7750_chunk0 : Leaf.unkPartM base3_7750_leaf base3_7750_leafM (List.take 32 base3_7750_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_7750_chunk1 : Leaf.unkPartM base3_7750_leaf base3_7750_leafM (List.take 32 (List.drop 32 base3_7750_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_7750_chunk2 : Leaf.unkPartM base3_7750_leaf base3_7750_leafM (List.take 32 (List.drop 64 base3_7750_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_7750_chunk3 : Leaf.unkPartM base3_7750_leaf base3_7750_leafM (List.take 32 (List.drop 96 base3_7750_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_7750_chunk4 : Leaf.unkPartM base3_7750_leaf base3_7750_leafM (List.take 32 (List.drop 128 base3_7750_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_7750_rest : Leaf.restPart base3_7750 base3_7750_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_7750_checked : Leaf.check base3_7750 [] base3_7750_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_7750) (ok := base3_7750_leaf) (chunks := [(List.take 32 base3_7750_U), (List.take 32 (List.drop 32 base3_7750_U)), (List.take 32 (List.drop 64 base3_7750_U)), (List.take 32 (List.drop 96 base3_7750_U)), (List.take 32 (List.drop 128 base3_7750_U))]) base3_7750_ok rfl ?_ base3_7750_leafM_ok ?_ base3_7750_rest
  · rw [base3_7750_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7750_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7750_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7750_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7750_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_7750_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 7751. A private group that is empty is not listed. -/
def base3_7751 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 5}, {1, 5}, {2, 5}, {3, 4}, {0, 1, 5}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 2, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_7751_nz : NeZero base3_7751.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_7751_U : List (Fin base3_7751.n × Fin base3_7751.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base3_7751_unknowns : base3_7751.unknownList = base3_7751_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_7751_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.paircap 4 5), 2),
    (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {3, 4} [0, 4, 5, 10]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 12]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.sees 0 5 [6, 7, 8, 9, 11]), 2), (.pos (.sees 3 5 [6, 7, 8, 9, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_7751_leafM : List (List ℕ) :=
  [[], [], [], [11], [13], [1073], [5177], [], [], [3008], [3008]]

/-- The masks are those of the entries. -/
theorem base3_7751_leafM_ok : base3_7751_leafM = base3_7751_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_7751_plainE : base3_7751.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_7751_inj : Function.Injective base3_7751.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_7751_ok : Leaf.okPart base3_7751 [] base3_7751_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_7751_chunk0 : Leaf.unkPartM base3_7751_leaf base3_7751_leafM (List.take 32 base3_7751_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_7751_chunk1 : Leaf.unkPartM base3_7751_leaf base3_7751_leafM (List.take 32 (List.drop 32 base3_7751_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_7751_chunk2 : Leaf.unkPartM base3_7751_leaf base3_7751_leafM (List.take 32 (List.drop 64 base3_7751_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_7751_chunk3 : Leaf.unkPartM base3_7751_leaf base3_7751_leafM (List.take 32 (List.drop 96 base3_7751_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_7751_rest : Leaf.restPart base3_7751 base3_7751_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_7751_checked : Leaf.check base3_7751 [] base3_7751_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_7751) (ok := base3_7751_leaf) (chunks := [(List.take 32 base3_7751_U), (List.take 32 (List.drop 32 base3_7751_U)), (List.take 32 (List.drop 64 base3_7751_U)), (List.take 32 (List.drop 96 base3_7751_U))]) base3_7751_ok rfl ?_ base3_7751_leafM_ok ?_ base3_7751_rest
  · rw [base3_7751_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7751_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7751_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7751_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_7751_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 7752. A private group that is empty is not listed. -/
def base3_7752 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 5}, {1, 5}, {2, 3}, {4, 5}, {0, 1, 5}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_7752_nz : NeZero base3_7752.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_7752_U : List (Fin base3_7752.n × Fin base3_7752.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base3_7752_unknowns : base3_7752.unknownList = base3_7752_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_7752_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 3), 2), (.pos (.cap 4), 1),
    (.pos (.cap 9), 1), (.pos (.floor {4} [0, 5]), 1), (.pos (.floor {1, 2} [0, 2, 3]), 1),
    (.pos (.impossibleFloor {2, 3} [0, 3, 4, 9]), 3), (.pos (.floor {2, 4} [0, 3, 5]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 9]), 1),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 12]), 1), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 1), (.pos (.pair 1 3 (none : Option (Fin 13))), 1), (.pos (.sees 0 3 [4, 9, 12]), 1),
    (.pos (.sees 0 5 [6, 7, 8, 10, 11]), 3), (.pos (.sees 3 5 [6, 7, 8, 10, 11]), 2), (.pos (.sees 4 5 [6, 7, 8, 10, 11]), 1),
    (.pos (.sees 9 5 [6, 7, 8, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_7752_leafM : List (List ℕ) :=
  [[], [], [], [], [33], [13], [], [41], [539], [541], [4665], [], [], [], [4624], [3520], [3520], [3520], [3520]]

/-- The masks are those of the entries. -/
theorem base3_7752_leafM_ok : base3_7752_leafM = base3_7752_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_7752_plainE : base3_7752.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_7752_inj : Function.Injective base3_7752.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_7752_ok : Leaf.okPart base3_7752 [] base3_7752_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_7752_chunk0 : Leaf.unkPartM base3_7752_leaf base3_7752_leafM (List.take 32 base3_7752_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_7752_chunk1 : Leaf.unkPartM base3_7752_leaf base3_7752_leafM (List.take 32 (List.drop 32 base3_7752_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_7752_chunk2 : Leaf.unkPartM base3_7752_leaf base3_7752_leafM (List.take 32 (List.drop 64 base3_7752_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_7752_chunk3 : Leaf.unkPartM base3_7752_leaf base3_7752_leafM (List.take 32 (List.drop 96 base3_7752_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_7752_rest : Leaf.restPart base3_7752 base3_7752_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_7752_checked : Leaf.check base3_7752 [] base3_7752_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_7752) (ok := base3_7752_leaf) (chunks := [(List.take 32 base3_7752_U), (List.take 32 (List.drop 32 base3_7752_U)), (List.take 32 (List.drop 64 base3_7752_U)), (List.take 32 (List.drop 96 base3_7752_U))]) base3_7752_ok rfl ?_ base3_7752_leafM_ok ?_ base3_7752_rest
  · rw [base3_7752_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7752_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7752_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7752_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_7752_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 7753. A private group that is empty is not listed. -/
def base3_7753 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 5}, {1, 5}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 5}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_7753_nz : NeZero base3_7753.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_7753_U : List (Fin base3_7753.n × Fin base3_7753.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (14 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (13 : Fin 15))]

theorem base3_7753_unknowns : base3_7753.unknownList = base3_7753_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_7753_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 3), 1), (.pos (.floor {2, 3} [0, 3, 4, 9]), 1),
    (.pos (.floor {2, 4} [0, 3, 5, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.pair 1 3 (none : Option (Fin 15))), 1), (.pos (.pair 2 3 (none : Option (Fin 15))), 1), (.pos (.sees 0 5 [6, 7, 8, 11, 12, 13]), 1),
    (.pos (.sees 3 5 [6, 7, 8, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_7753_leafM : List (List ℕ) :=
  [[], [], [537], [1065], [], [], [], [], [14784], [14784]]

/-- The masks are those of the entries. -/
theorem base3_7753_leafM_ok : base3_7753_leafM = base3_7753_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_7753_plainE : base3_7753.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_7753_inj : Function.Injective base3_7753.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_7753_ok : Leaf.okPart base3_7753 [] base3_7753_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_7753_chunk0 : Leaf.unkPartM base3_7753_leaf base3_7753_leafM (List.take 32 base3_7753_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_7753_chunk1 : Leaf.unkPartM base3_7753_leaf base3_7753_leafM (List.take 32 (List.drop 32 base3_7753_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_7753_chunk2 : Leaf.unkPartM base3_7753_leaf base3_7753_leafM (List.take 32 (List.drop 64 base3_7753_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_7753_chunk3 : Leaf.unkPartM base3_7753_leaf base3_7753_leafM (List.take 32 (List.drop 96 base3_7753_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_7753_chunk4 : Leaf.unkPartM base3_7753_leaf base3_7753_leafM (List.take 32 (List.drop 128 base3_7753_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_7753_rest : Leaf.restPart base3_7753 base3_7753_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_7753_checked : Leaf.check base3_7753 [] base3_7753_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_7753) (ok := base3_7753_leaf) (chunks := [(List.take 32 base3_7753_U), (List.take 32 (List.drop 32 base3_7753_U)), (List.take 32 (List.drop 64 base3_7753_U)), (List.take 32 (List.drop 96 base3_7753_U)), (List.take 32 (List.drop 128 base3_7753_U))]) base3_7753_ok rfl ?_ base3_7753_leafM_ok ?_ base3_7753_rest
  · rw [base3_7753_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7753_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7753_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7753_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7753_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_7753_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 7754. A private group that is empty is not listed. -/
def base3_7754 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 5}, {1, 5}, {2, 3}, {2, 5}, {3, 4}, {4, 5}, {0, 1, 5}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_7754_nz : NeZero base3_7754.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_7754_U : List (Fin base3_7754.n × Fin base3_7754.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (14 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (13 : Fin 15))]

theorem base3_7754_unknowns : base3_7754.unknownList = base3_7754_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_7754_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.paircap 5 9), 1), (.pos (.floor {4} [0, 5]), 3), (.pos (.floor {0, 2} [0, 1, 3]), 1),
    (.pos (.floor {0, 3} [0, 1, 4]), 1), (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {2, 3} [0, 3, 4, 9]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 11, 14]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 3),
    (.pos (.contact 0 3), 1), (.pos (.pair 2 4 (none : Option (Fin 15))), 1), (.pos (.sees 0 3 [4, 9, 11, 14]), 2),
    (.pos (.sees 0 5 [6, 7, 8, 10, 12, 13]), 4), (.pos (.sees 3 5 [6, 7, 8, 10, 12, 13]), 1), (.pos (.sees 4 5 [6, 7, 8, 10, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_7754_leafM : List (List ℕ) :=
  [[], [], [], [], [33], [11], [19], [13], [537], [19001], [], [], [], [], [18960], [13760], [13760], [13760]]

/-- The masks are those of the entries. -/
theorem base3_7754_leafM_ok : base3_7754_leafM = base3_7754_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_7754_plainE : base3_7754.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_7754_inj : Function.Injective base3_7754.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_7754_ok : Leaf.okPart base3_7754 [] base3_7754_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_7754_chunk0 : Leaf.unkPartM base3_7754_leaf base3_7754_leafM (List.take 32 base3_7754_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_7754_chunk1 : Leaf.unkPartM base3_7754_leaf base3_7754_leafM (List.take 32 (List.drop 32 base3_7754_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_7754_chunk2 : Leaf.unkPartM base3_7754_leaf base3_7754_leafM (List.take 32 (List.drop 64 base3_7754_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_7754_chunk3 : Leaf.unkPartM base3_7754_leaf base3_7754_leafM (List.take 32 (List.drop 96 base3_7754_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_7754_chunk4 : Leaf.unkPartM base3_7754_leaf base3_7754_leafM (List.take 32 (List.drop 128 base3_7754_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_7754_rest : Leaf.restPart base3_7754 base3_7754_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_7754_checked : Leaf.check base3_7754 [] base3_7754_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_7754) (ok := base3_7754_leaf) (chunks := [(List.take 32 base3_7754_U), (List.take 32 (List.drop 32 base3_7754_U)), (List.take 32 (List.drop 64 base3_7754_U)), (List.take 32 (List.drop 96 base3_7754_U)), (List.take 32 (List.drop 128 base3_7754_U))]) base3_7754_ok rfl ?_ base3_7754_leafM_ok ?_ base3_7754_rest
  · rw [base3_7754_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7754_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7754_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7754_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7754_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_7754_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 7755. A private group that is empty is not listed. -/
def base3_7755 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 5}, {1, 5}, {2, 3}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 5}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_7755_nz : NeZero base3_7755.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_7755_U : List (Fin base3_7755.n × Fin base3_7755.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (14 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (13 : Fin 15))]

theorem base3_7755_unknowns : base3_7755.unknownList = base3_7755_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_7755_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.paircap 5 9), 1), (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {1, 3} [0, 2, 4]), 1),
    (.pos (.floor {2, 3} [0, 3, 4, 9]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 10, 14]), 1), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 5), 1), (.pos (.pair 1 3 (none : Option (Fin 15))), 1), (.pos (.pair 1 4 (none : Option (Fin 15))), 1),
    (.pos (.sees 0 5 [6, 7, 8, 11, 12, 13]), 2), (.pos (.sees 3 5 [6, 7, 8, 11, 12, 13]), 1), (.pos (.sees 4 5 [6, 7, 8, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_7755_leafM : List (List ℕ) :=
  [[], [], [], [], [13], [21], [537], [17977], [], [], [], [], [14784], [14784], [14784]]

/-- The masks are those of the entries. -/
theorem base3_7755_leafM_ok : base3_7755_leafM = base3_7755_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_7755_plainE : base3_7755.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_7755_inj : Function.Injective base3_7755.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_7755_ok : Leaf.okPart base3_7755 [] base3_7755_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_7755_chunk0 : Leaf.unkPartM base3_7755_leaf base3_7755_leafM (List.take 32 base3_7755_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_7755_chunk1 : Leaf.unkPartM base3_7755_leaf base3_7755_leafM (List.take 32 (List.drop 32 base3_7755_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_7755_chunk2 : Leaf.unkPartM base3_7755_leaf base3_7755_leafM (List.take 32 (List.drop 64 base3_7755_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_7755_chunk3 : Leaf.unkPartM base3_7755_leaf base3_7755_leafM (List.take 32 (List.drop 96 base3_7755_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_7755_chunk4 : Leaf.unkPartM base3_7755_leaf base3_7755_leafM (List.take 32 (List.drop 128 base3_7755_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_7755_rest : Leaf.restPart base3_7755 base3_7755_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_7755_checked : Leaf.check base3_7755 [] base3_7755_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_7755) (ok := base3_7755_leaf) (chunks := [(List.take 32 base3_7755_U), (List.take 32 (List.drop 32 base3_7755_U)), (List.take 32 (List.drop 64 base3_7755_U)), (List.take 32 (List.drop 96 base3_7755_U)), (List.take 32 (List.drop 128 base3_7755_U))]) base3_7755_ok rfl ?_ base3_7755_leafM_ok ?_ base3_7755_rest
  · rw [base3_7755_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7755_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7755_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7755_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7755_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_7755_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 7756. A private group that is empty is not listed. -/
def base3_7756 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 5}, {1, 5}, {2, 3}, {3, 4}, {4, 5}, {0, 1, 5}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_7756_nz : NeZero base3_7756.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_7756_U : List (Fin base3_7756.n × Fin base3_7756.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base3_7756_unknowns : base3_7756.unknownList = base3_7756_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_7756_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.paircap 5 9), 1), (.pos (.floor {4} [0, 5]), 3), (.pos (.floor {0, 2} [0, 1, 3]), 1),
    (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {1, 3} [0, 2, 4]), 1), (.pos (.floor {2, 3} [0, 3, 4, 9]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 10, 13]), 1), (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 3), 1), (.pos (.pair 1 4 (none : Option (Fin 14))), 1), (.pos (.sees 0 3 [4, 9, 10, 13]), 2),
    (.pos (.sees 0 5 [6, 7, 8, 11, 12]), 4), (.pos (.sees 3 5 [6, 7, 8, 11, 12]), 1), (.pos (.sees 4 5 [6, 7, 8, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_7756_leafM : List (List ℕ) :=
  [[], [], [], [], [33], [11], [13], [21], [537], [9785], [], [], [], [], [9744], [6592], [6592], [6592]]

/-- The masks are those of the entries. -/
theorem base3_7756_leafM_ok : base3_7756_leafM = base3_7756_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_7756_plainE : base3_7756.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_7756_inj : Function.Injective base3_7756.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_7756_ok : Leaf.okPart base3_7756 [] base3_7756_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_7756_chunk0 : Leaf.unkPartM base3_7756_leaf base3_7756_leafM (List.take 32 base3_7756_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_7756_chunk1 : Leaf.unkPartM base3_7756_leaf base3_7756_leafM (List.take 32 (List.drop 32 base3_7756_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_7756_chunk2 : Leaf.unkPartM base3_7756_leaf base3_7756_leafM (List.take 32 (List.drop 64 base3_7756_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_7756_chunk3 : Leaf.unkPartM base3_7756_leaf base3_7756_leafM (List.take 32 (List.drop 96 base3_7756_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_7756_chunk4 : Leaf.unkPartM base3_7756_leaf base3_7756_leafM (List.take 32 (List.drop 128 base3_7756_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_7756_rest : Leaf.restPart base3_7756 base3_7756_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_7756_checked : Leaf.check base3_7756 [] base3_7756_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_7756) (ok := base3_7756_leaf) (chunks := [(List.take 32 base3_7756_U), (List.take 32 (List.drop 32 base3_7756_U)), (List.take 32 (List.drop 64 base3_7756_U)), (List.take 32 (List.drop 96 base3_7756_U)), (List.take 32 (List.drop 128 base3_7756_U))]) base3_7756_ok rfl ?_ base3_7756_leafM_ok ?_ base3_7756_rest
  · rw [base3_7756_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7756_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7756_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7756_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7756_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_7756_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 7757. A private group that is empty is not listed. -/
def base3_7757 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 5}, {1, 5}, {2, 3}, {3, 5}, {4, 5}, {0, 1, 5}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_7757_nz : NeZero base3_7757.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_7757_U : List (Fin base3_7757.n × Fin base3_7757.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base3_7757_unknowns : base3_7757.unknownList = base3_7757_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_7757_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {4} [0, 5]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 9 3 4), 1), (.pos (.sees 0 5 [6, 7, 8, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_7757_leafM : List (List ℕ) :=
  [[], [17], [33], [], [], [], [], [7616]]

/-- The masks are those of the entries. -/
theorem base3_7757_leafM_ok : base3_7757_leafM = base3_7757_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_7757_plainE : base3_7757.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_7757_inj : Function.Injective base3_7757.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_7757_ok : Leaf.okPart base3_7757 [] base3_7757_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_7757_chunk0 : Leaf.unkPartM base3_7757_leaf base3_7757_leafM (List.take 32 base3_7757_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_7757_chunk1 : Leaf.unkPartM base3_7757_leaf base3_7757_leafM (List.take 32 (List.drop 32 base3_7757_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_7757_chunk2 : Leaf.unkPartM base3_7757_leaf base3_7757_leafM (List.take 32 (List.drop 64 base3_7757_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_7757_chunk3 : Leaf.unkPartM base3_7757_leaf base3_7757_leafM (List.take 32 (List.drop 96 base3_7757_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_7757_rest : Leaf.restPart base3_7757 base3_7757_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_7757_checked : Leaf.check base3_7757 [] base3_7757_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_7757) (ok := base3_7757_leaf) (chunks := [(List.take 32 base3_7757_U), (List.take 32 (List.drop 32 base3_7757_U)), (List.take 32 (List.drop 64 base3_7757_U)), (List.take 32 (List.drop 96 base3_7757_U))]) base3_7757_ok rfl ?_ base3_7757_leafM_ok ?_ base3_7757_rest
  · rw [base3_7757_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7757_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7757_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7757_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_7757_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 7758. A private group that is empty is not listed. -/
def base3_7758 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 5}, {1, 5}, {2, 5}, {3, 4}, {0, 1, 5}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_7758_nz : NeZero base3_7758.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_7758_U : List (Fin base3_7758.n × Fin base3_7758.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base3_7758_unknowns : base3_7758.unknownList = base3_7758_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_7758_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.paircap 4 5), 2),
    (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {3, 4} [0, 4, 5, 10]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 12]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.sees 0 5 [6, 7, 8, 9, 11]), 2), (.pos (.sees 3 5 [6, 7, 8, 9, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_7758_leafM : List (List ℕ) :=
  [[], [], [], [11], [13], [1073], [5177], [], [], [3008], [3008]]

/-- The masks are those of the entries. -/
theorem base3_7758_leafM_ok : base3_7758_leafM = base3_7758_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_7758_plainE : base3_7758.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_7758_inj : Function.Injective base3_7758.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_7758_ok : Leaf.okPart base3_7758 [] base3_7758_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_7758_chunk0 : Leaf.unkPartM base3_7758_leaf base3_7758_leafM (List.take 32 base3_7758_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_7758_chunk1 : Leaf.unkPartM base3_7758_leaf base3_7758_leafM (List.take 32 (List.drop 32 base3_7758_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_7758_chunk2 : Leaf.unkPartM base3_7758_leaf base3_7758_leafM (List.take 32 (List.drop 64 base3_7758_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_7758_chunk3 : Leaf.unkPartM base3_7758_leaf base3_7758_leafM (List.take 32 (List.drop 96 base3_7758_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_7758_rest : Leaf.restPart base3_7758 base3_7758_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_7758_checked : Leaf.check base3_7758 [] base3_7758_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_7758) (ok := base3_7758_leaf) (chunks := [(List.take 32 base3_7758_U), (List.take 32 (List.drop 32 base3_7758_U)), (List.take 32 (List.drop 64 base3_7758_U)), (List.take 32 (List.drop 96 base3_7758_U))]) base3_7758_ok rfl ?_ base3_7758_leafM_ok ?_ base3_7758_rest
  · rw [base3_7758_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7758_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7758_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7758_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_7758_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 7759. A private group that is empty is not listed. -/
def base3_7759 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 5}, {1, 5}, {2, 5}, {3, 4}, {3, 5}, {0, 1, 5}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_7759_nz : NeZero base3_7759.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_7759_U : List (Fin base3_7759.n × Fin base3_7759.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base3_7759_unknowns : base3_7759.unknownList = base3_7759_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_7759_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.paircap 4 5), 1),
    (.pos (.floor {3} [0, 4]), 1), (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {1, 2} [0, 2, 3]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 13]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.sees 0 4 [5, 10, 13]), 1), (.pos (.sees 0 5 [6, 7, 8, 9, 11, 12]), 2), (.pos (.sees 3 5 [6, 7, 8, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_7759_leafM : List (List ℕ) :=
  [[], [], [], [17], [11], [13], [9273], [], [], [9248], [7104], [7104]]

/-- The masks are those of the entries. -/
theorem base3_7759_leafM_ok : base3_7759_leafM = base3_7759_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_7759_plainE : base3_7759.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_7759_inj : Function.Injective base3_7759.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_7759_ok : Leaf.okPart base3_7759 [] base3_7759_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_7759_chunk0 : Leaf.unkPartM base3_7759_leaf base3_7759_leafM (List.take 32 base3_7759_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_7759_chunk1 : Leaf.unkPartM base3_7759_leaf base3_7759_leafM (List.take 32 (List.drop 32 base3_7759_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_7759_chunk2 : Leaf.unkPartM base3_7759_leaf base3_7759_leafM (List.take 32 (List.drop 64 base3_7759_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_7759_chunk3 : Leaf.unkPartM base3_7759_leaf base3_7759_leafM (List.take 32 (List.drop 96 base3_7759_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_7759_rest : Leaf.restPart base3_7759 base3_7759_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_7759_checked : Leaf.check base3_7759 [] base3_7759_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_7759) (ok := base3_7759_leaf) (chunks := [(List.take 32 base3_7759_U), (List.take 32 (List.drop 32 base3_7759_U)), (List.take 32 (List.drop 64 base3_7759_U)), (List.take 32 (List.drop 96 base3_7759_U))]) base3_7759_ok rfl ?_ base3_7759_leafM_ok ?_ base3_7759_rest
  · rw [base3_7759_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7759_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7759_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_7759_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_7759_chunk3

end Erdos151
