import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 14980 to 14999 of the count triple (7, 19, 37) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 14980. A private group that is empty is not listed. -/
def base3_14980 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {1, 5}, {2, 4}, {3, 4}, {1, 3, 5}, {2, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_14980_nz : NeZero base3_14980.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_14980_U : List (Fin base3_14980.n × Fin base3_14980.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (5 : Fin 14))]

theorem base3_14980_unknowns : base3_14980.unknownList = base3_14980_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_14980_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 5), 1), (.pos (.floor {2, 4} [0, 3, 5, 10]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.pair 2 5 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 5 [6, 8, 9, 12, 13]), 1), (.pos (.sees 5 5 [6, 8, 9, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_14980_leafM : List (List ℕ) :=
  [[], [], [1065], [2097], [], [], [], [], [], [13120], [13120]]

/-- The masks are those of the entries. -/
theorem base3_14980_leafM_ok : base3_14980_leafM = base3_14980_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_14980_plainE : base3_14980.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_14980_inj : Function.Injective base3_14980.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_14980_ok : Leaf.okPart base3_14980 [] base3_14980_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_14980_chunk0 : Leaf.unkPartM base3_14980_leaf base3_14980_leafM (List.take 32 base3_14980_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_14980_chunk1 : Leaf.unkPartM base3_14980_leaf base3_14980_leafM (List.take 32 (List.drop 32 base3_14980_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_14980_chunk2 : Leaf.unkPartM base3_14980_leaf base3_14980_leafM (List.take 32 (List.drop 64 base3_14980_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_14980_chunk3 : Leaf.unkPartM base3_14980_leaf base3_14980_leafM (List.take 32 (List.drop 96 base3_14980_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_14980_rest : Leaf.restPart base3_14980 base3_14980_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_14980_checked : Leaf.check base3_14980 [] base3_14980_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_14980) (ok := base3_14980_leaf) (chunks := [(List.take 32 base3_14980_U), (List.take 32 (List.drop 32 base3_14980_U)), (List.take 32 (List.drop 64 base3_14980_U)), (List.take 32 (List.drop 96 base3_14980_U))]) base3_14980_ok rfl ?_ base3_14980_leafM_ok ?_ base3_14980_rest
  · rw [base3_14980_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14980_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14980_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14980_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_14980_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 14981. A private group that is empty is not listed. -/
def base3_14981 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {1, 5}, {2, 4}, {3, 4}, {1, 3, 5}, {2, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_14981_nz : NeZero base3_14981.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_14981_U : List (Fin base3_14981.n × Fin base3_14981.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (5 : Fin 14))]

theorem base3_14981_unknowns : base3_14981.unknownList = base3_14981_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_14981_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 5), 1), (.pos (.floor {2, 4} [0, 3, 5, 10]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.pair 2 5 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 5 [6, 8, 9, 12, 13]), 1), (.pos (.sees 5 5 [6, 8, 9, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_14981_leafM : List (List ℕ) :=
  [[], [], [1065], [2097], [], [], [], [], [], [13120], [13120]]

/-- The masks are those of the entries. -/
theorem base3_14981_leafM_ok : base3_14981_leafM = base3_14981_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_14981_plainE : base3_14981.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_14981_inj : Function.Injective base3_14981.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_14981_ok : Leaf.okPart base3_14981 [] base3_14981_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_14981_chunk0 : Leaf.unkPartM base3_14981_leaf base3_14981_leafM (List.take 32 base3_14981_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_14981_chunk1 : Leaf.unkPartM base3_14981_leaf base3_14981_leafM (List.take 32 (List.drop 32 base3_14981_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_14981_chunk2 : Leaf.unkPartM base3_14981_leaf base3_14981_leafM (List.take 32 (List.drop 64 base3_14981_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_14981_chunk3 : Leaf.unkPartM base3_14981_leaf base3_14981_leafM (List.take 32 (List.drop 96 base3_14981_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_14981_rest : Leaf.restPart base3_14981 base3_14981_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_14981_checked : Leaf.check base3_14981 [] base3_14981_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_14981) (ok := base3_14981_leaf) (chunks := [(List.take 32 base3_14981_U), (List.take 32 (List.drop 32 base3_14981_U)), (List.take 32 (List.drop 64 base3_14981_U)), (List.take 32 (List.drop 96 base3_14981_U))]) base3_14981_ok rfl ?_ base3_14981_leafM_ok ?_ base3_14981_rest
  · rw [base3_14981_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14981_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14981_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14981_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_14981_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 14982. A private group that is empty is not listed. -/
def base3_14982 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {1, 5}, {2, 4}, {3, 4}, {4, 5}, {1, 3, 5}, {2, 3, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_14982_nz : NeZero base3_14982.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_14982_U : List (Fin base3_14982.n × Fin base3_14982.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (5 : Fin 15))]

theorem base3_14982_unknowns : base3_14982.unknownList = base3_14982_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_14982_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 5), 1), (.pos (.floor {2, 4} [0, 3, 5, 10]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 5 6 (some 12 : Option (Fin 15))), 1), (.pos (.sees 0 5 [6, 8, 9, 12, 13, 14]), 1),
    (.pos (.sees 5 0 [1, 7, 8]), 1), (.pos (.sees 5 1 [2, 9, 13]), 1), (.pos (.sees 14 4 [5, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_14982_leafM : List (List ℕ) :=
  [[], [], [1065], [2097], [], [], [], [], [29504], [386], [8708], [7200]]

/-- The masks are those of the entries. -/
theorem base3_14982_leafM_ok : base3_14982_leafM = base3_14982_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_14982_plainE : base3_14982.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_14982_inj : Function.Injective base3_14982.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_14982_ok : Leaf.okPart base3_14982 [] base3_14982_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_14982_chunk0 : Leaf.unkPartM base3_14982_leaf base3_14982_leafM (List.take 32 base3_14982_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_14982_chunk1 : Leaf.unkPartM base3_14982_leaf base3_14982_leafM (List.take 32 (List.drop 32 base3_14982_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_14982_chunk2 : Leaf.unkPartM base3_14982_leaf base3_14982_leafM (List.take 32 (List.drop 64 base3_14982_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_14982_chunk3 : Leaf.unkPartM base3_14982_leaf base3_14982_leafM (List.take 32 (List.drop 96 base3_14982_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_14982_chunk4 : Leaf.unkPartM base3_14982_leaf base3_14982_leafM (List.take 32 (List.drop 128 base3_14982_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_14982_rest : Leaf.restPart base3_14982 base3_14982_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_14982_checked : Leaf.check base3_14982 [] base3_14982_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_14982) (ok := base3_14982_leaf) (chunks := [(List.take 32 base3_14982_U), (List.take 32 (List.drop 32 base3_14982_U)), (List.take 32 (List.drop 64 base3_14982_U)), (List.take 32 (List.drop 96 base3_14982_U)), (List.take 32 (List.drop 128 base3_14982_U))]) base3_14982_ok rfl ?_ base3_14982_leafM_ok ?_ base3_14982_rest
  · rw [base3_14982_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14982_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14982_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14982_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14982_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_14982_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 14983. A private group that is empty is not listed. -/
def base3_14983 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {1, 5}, {2, 4}, {3, 4}, {1, 3, 5}, {3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_14983_nz : NeZero base3_14983.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_14983_U : List (Fin base3_14983.n × Fin base3_14983.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_14983_unknowns : base3_14983.unknownList = base3_14983_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_14983_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 5), 1), (.pos (.floor {2, 4} [0, 3, 5, 10]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.pair 2 5 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 5 [6, 8, 9, 12, 13]), 1), (.pos (.sees 5 5 [6, 8, 9, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_14983_leafM : List (List ℕ) :=
  [[], [], [1065], [2097], [], [], [], [], [], [13120], [13120]]

/-- The masks are those of the entries. -/
theorem base3_14983_leafM_ok : base3_14983_leafM = base3_14983_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_14983_plainE : base3_14983.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_14983_inj : Function.Injective base3_14983.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_14983_ok : Leaf.okPart base3_14983 [] base3_14983_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_14983_chunk0 : Leaf.unkPartM base3_14983_leaf base3_14983_leafM (List.take 32 base3_14983_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_14983_chunk1 : Leaf.unkPartM base3_14983_leaf base3_14983_leafM (List.take 32 (List.drop 32 base3_14983_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_14983_chunk2 : Leaf.unkPartM base3_14983_leaf base3_14983_leafM (List.take 32 (List.drop 64 base3_14983_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_14983_chunk3 : Leaf.unkPartM base3_14983_leaf base3_14983_leafM (List.take 32 (List.drop 96 base3_14983_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_14983_rest : Leaf.restPart base3_14983 base3_14983_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_14983_checked : Leaf.check base3_14983 [] base3_14983_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_14983) (ok := base3_14983_leaf) (chunks := [(List.take 32 base3_14983_U), (List.take 32 (List.drop 32 base3_14983_U)), (List.take 32 (List.drop 64 base3_14983_U)), (List.take 32 (List.drop 96 base3_14983_U))]) base3_14983_ok rfl ?_ base3_14983_leafM_ok ?_ base3_14983_rest
  · rw [base3_14983_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14983_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14983_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14983_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_14983_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 14984. A private group that is empty is not listed. -/
def base3_14984 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {1, 5}, {2, 4}, {3, 5}, {1, 3, 5}, {3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_14984_nz : NeZero base3_14984.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_14984_U : List (Fin base3_14984.n × Fin base3_14984.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_14984_unknowns : base3_14984.unknownList = base3_14984_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_14984_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 3), 1), (.pos (.floor {0, 2} [0, 1, 3, 7]), 1),
    (.pos (.floor {2, 4} [0, 3, 5, 10]), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 4), 1),
    (.pos (.pair 2 3 (none : Option (Fin 14))), 1), (.pos (.pair 3 4 (none : Option (Fin 14))), 1), (.pos (.sees 0 5 [6, 8, 9, 11, 12, 13]), 1),
    (.pos (.sees 3 5 [6, 8, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_14984_leafM : List (List ℕ) :=
  [[], [], [139], [1065], [], [], [], [], [15168], [15168]]

/-- The masks are those of the entries. -/
theorem base3_14984_leafM_ok : base3_14984_leafM = base3_14984_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_14984_plainE : base3_14984.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_14984_inj : Function.Injective base3_14984.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_14984_ok : Leaf.okPart base3_14984 [] base3_14984_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_14984_chunk0 : Leaf.unkPartM base3_14984_leaf base3_14984_leafM (List.take 32 base3_14984_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_14984_chunk1 : Leaf.unkPartM base3_14984_leaf base3_14984_leafM (List.take 32 (List.drop 32 base3_14984_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_14984_chunk2 : Leaf.unkPartM base3_14984_leaf base3_14984_leafM (List.take 32 (List.drop 64 base3_14984_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_14984_chunk3 : Leaf.unkPartM base3_14984_leaf base3_14984_leafM (List.take 32 (List.drop 96 base3_14984_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_14984_rest : Leaf.restPart base3_14984 base3_14984_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_14984_checked : Leaf.check base3_14984 [] base3_14984_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_14984) (ok := base3_14984_leaf) (chunks := [(List.take 32 base3_14984_U), (List.take 32 (List.drop 32 base3_14984_U)), (List.take 32 (List.drop 64 base3_14984_U)), (List.take 32 (List.drop 96 base3_14984_U))]) base3_14984_ok rfl ?_ base3_14984_leafM_ok ?_ base3_14984_rest
  · rw [base3_14984_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14984_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14984_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14984_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_14984_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 14985. A private group that is empty is not listed. -/
def base3_14985 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 2}, {0, 5}, {1, 5}, {2, 4}, {2, 5}, {3, 4}, {1, 3, 5}, {3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_14985_nz : NeZero base3_14985.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_14985_U : List (Fin base3_14985.n × Fin base3_14985.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (7 : Fin 15))]

theorem base3_14985_unknowns : base3_14985.unknownList = base3_14985_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_14985_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 5), 1), (.pos (.floor {2, 4} [0, 3, 5, 10]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 12]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 3), 1), (.pos (.pair 1 5 (none : Option (Fin 15))), 1), (.pos (.pair 2 5 (none : Option (Fin 15))), 1),
    (.pos (.sees 0 5 [6, 8, 9, 11, 13, 14]), 1), (.pos (.sees 5 5 [6, 8, 9, 11, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_14985_leafM : List (List ℕ) :=
  [[], [], [1065], [4145], [], [], [], [], [], [27456], [27456]]

/-- The masks are those of the entries. -/
theorem base3_14985_leafM_ok : base3_14985_leafM = base3_14985_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_14985_plainE : base3_14985.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_14985_inj : Function.Injective base3_14985.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_14985_ok : Leaf.okPart base3_14985 [] base3_14985_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_14985_chunk0 : Leaf.unkPartM base3_14985_leaf base3_14985_leafM (List.take 32 base3_14985_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_14985_chunk1 : Leaf.unkPartM base3_14985_leaf base3_14985_leafM (List.take 32 (List.drop 32 base3_14985_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_14985_chunk2 : Leaf.unkPartM base3_14985_leaf base3_14985_leafM (List.take 32 (List.drop 64 base3_14985_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_14985_chunk3 : Leaf.unkPartM base3_14985_leaf base3_14985_leafM (List.take 32 (List.drop 96 base3_14985_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_14985_chunk4 : Leaf.unkPartM base3_14985_leaf base3_14985_leafM (List.take 32 (List.drop 128 base3_14985_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_14985_rest : Leaf.restPart base3_14985 base3_14985_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_14985_checked : Leaf.check base3_14985 [] base3_14985_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_14985) (ok := base3_14985_leaf) (chunks := [(List.take 32 base3_14985_U), (List.take 32 (List.drop 32 base3_14985_U)), (List.take 32 (List.drop 64 base3_14985_U)), (List.take 32 (List.drop 96 base3_14985_U)), (List.take 32 (List.drop 128 base3_14985_U))]) base3_14985_ok rfl ?_ base3_14985_leafM_ok ?_ base3_14985_rest
  · rw [base3_14985_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14985_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14985_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14985_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14985_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_14985_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 14986. A private group that is empty is not listed. -/
def base3_14986 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 5}, {1, 5}, {2, 3}, {3, 4}, {0, 2, 5}, {2, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 2, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_14986_nz : NeZero base3_14986.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_14986_U : List (Fin base3_14986.n × Fin base3_14986.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (4 : Fin 13))]

theorem base3_14986_unknowns : base3_14986.unknownList = base3_14986_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_14986_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 4), 1), (.pos (.floor {2, 3} [0, 3, 4, 9]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.pair 4 6 (none : Option (Fin 13))), 1), (.pos (.sees 0 5 [6, 7, 8, 11, 12]), 1), (.pos (.sees 4 0 [1, 7, 11]), 1),
    (.pos (.sees 4 1 [2, 8]), 1), (.pos (.sees 12 3 [4, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_14986_leafM : List (List ℕ) :=
  [[], [], [537], [1073], [], [], [], [6592], [2178], [260], [1552]]

/-- The masks are those of the entries. -/
theorem base3_14986_leafM_ok : base3_14986_leafM = base3_14986_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_14986_plainE : base3_14986.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_14986_inj : Function.Injective base3_14986.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_14986_ok : Leaf.okPart base3_14986 [] base3_14986_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_14986_chunk0 : Leaf.unkPartM base3_14986_leaf base3_14986_leafM (List.take 32 base3_14986_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_14986_chunk1 : Leaf.unkPartM base3_14986_leaf base3_14986_leafM (List.take 32 (List.drop 32 base3_14986_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_14986_chunk2 : Leaf.unkPartM base3_14986_leaf base3_14986_leafM (List.take 32 (List.drop 64 base3_14986_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_14986_chunk3 : Leaf.unkPartM base3_14986_leaf base3_14986_leafM (List.take 32 (List.drop 96 base3_14986_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_14986_rest : Leaf.restPart base3_14986 base3_14986_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_14986_checked : Leaf.check base3_14986 [] base3_14986_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_14986) (ok := base3_14986_leaf) (chunks := [(List.take 32 base3_14986_U), (List.take 32 (List.drop 32 base3_14986_U)), (List.take 32 (List.drop 64 base3_14986_U)), (List.take 32 (List.drop 96 base3_14986_U))]) base3_14986_ok rfl ?_ base3_14986_leafM_ok ?_ base3_14986_rest
  · rw [base3_14986_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14986_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14986_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14986_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_14986_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 14987. A private group that is empty is not listed. -/
def base3_14987 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {4, 5}, {0, 2, 5}, {3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_14987_nz : NeZero base3_14987.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_14987_U : List (Fin base3_14987.n × Fin base3_14987.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (9 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (10 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (9 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (4 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (2 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (7 : Fin 12))]

theorem base3_14987_unknowns : base3_14987.unknownList = base3_14987_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_14987_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 4), 1),
    (.pos (.paircap 5 6), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {0, 4} [0, 1, 5]), 1),
    (.pos (.floor {2, 3} [0, 3, 4, 8]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 9, 11]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.pair 1 4 (none : Option (Fin 12))), 1), (.pos (.sees 0 2 [3, 8, 10]), 1), (.pos (.sees 0 5 [6, 9, 10, 11]), 1),
    (.pos (.sees 1 2 [3, 8, 10]), 1), (.pos (.sees 1 5 [6, 9, 10, 11]), 1), (.pos (.sees 10 3 [4, 8, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_14987_leafM : List (List ℕ) :=
  [[], [], [], [], [], [35], [281], [151], [2673], [], [], [], [], [1288], [3648], [1288], [3648], [2320]]

/-- The masks are those of the entries. -/
theorem base3_14987_leafM_ok : base3_14987_leafM = base3_14987_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_14987_plainE : base3_14987.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_14987_inj : Function.Injective base3_14987.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_14987_ok : Leaf.okPart base3_14987 [] base3_14987_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_14987_chunk0 : Leaf.unkPartM base3_14987_leaf base3_14987_leafM (List.take 32 base3_14987_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_14987_chunk1 : Leaf.unkPartM base3_14987_leaf base3_14987_leafM (List.take 32 (List.drop 32 base3_14987_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_14987_chunk2 : Leaf.unkPartM base3_14987_leaf base3_14987_leafM (List.take 32 (List.drop 64 base3_14987_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_14987_chunk3 : Leaf.unkPartM base3_14987_leaf base3_14987_leafM (List.take 32 (List.drop 96 base3_14987_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_14987_rest : Leaf.restPart base3_14987 base3_14987_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_14987_checked : Leaf.check base3_14987 [] base3_14987_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_14987) (ok := base3_14987_leaf) (chunks := [(List.take 32 base3_14987_U), (List.take 32 (List.drop 32 base3_14987_U)), (List.take 32 (List.drop 64 base3_14987_U)), (List.take 32 (List.drop 96 base3_14987_U))]) base3_14987_ok rfl ?_ base3_14987_leafM_ok ?_ base3_14987_rest
  · rw [base3_14987_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14987_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14987_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14987_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_14987_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 14988. A private group that is empty is not listed. -/
def base3_14988 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 2, 5}, {3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_14988_nz : NeZero base3_14988.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_14988_U : List (Fin base3_14988.n × Fin base3_14988.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_14988_unknowns : base3_14988.unknownList = base3_14988_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_14988_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 2), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 8, 9]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11, 13]), 1),
    (.pos (.contact 0 1), 2), (.pos (.pair 1 4 (none : Option (Fin 14))), 2), (.pos (.pair 1 5 (none : Option (Fin 14))), 2),
    (.pos (.sees 0 2 [3, 8, 9, 12]), 1), (.pos (.sees 0 5 [6, 10, 11, 12, 13]), 1), (.pos (.sees 1 2 [3, 8, 9, 12]), 2),
    (.pos (.sees 1 5 [6, 10, 11, 12, 13]), 2), (.pos (.sees 12 3 [4, 8, 10, 13]), 1), (.pos (.sees 12 4 [5, 9, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_14988_leafM : List (List ℕ) :=
  [[], [], [], [], [], [151], [167], [825], [11377], [], [], [], [4872], [15424], [4872], [15424], [9488], [10784]]

/-- The masks are those of the entries. -/
theorem base3_14988_leafM_ok : base3_14988_leafM = base3_14988_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_14988_plainE : base3_14988.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_14988_inj : Function.Injective base3_14988.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_14988_ok : Leaf.okPart base3_14988 [] base3_14988_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_14988_chunk0 : Leaf.unkPartM base3_14988_leaf base3_14988_leafM (List.take 32 base3_14988_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_14988_chunk1 : Leaf.unkPartM base3_14988_leaf base3_14988_leafM (List.take 32 (List.drop 32 base3_14988_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_14988_chunk2 : Leaf.unkPartM base3_14988_leaf base3_14988_leafM (List.take 32 (List.drop 64 base3_14988_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_14988_chunk3 : Leaf.unkPartM base3_14988_leaf base3_14988_leafM (List.take 32 (List.drop 96 base3_14988_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_14988_rest : Leaf.restPart base3_14988 base3_14988_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_14988_checked : Leaf.check base3_14988 [] base3_14988_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_14988) (ok := base3_14988_leaf) (chunks := [(List.take 32 base3_14988_U), (List.take 32 (List.drop 32 base3_14988_U)), (List.take 32 (List.drop 64 base3_14988_U)), (List.take 32 (List.drop 96 base3_14988_U))]) base3_14988_ok rfl ?_ base3_14988_leafM_ok ?_ base3_14988_rest
  · rw [base3_14988_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14988_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14988_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14988_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_14988_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 14989. A private group that is empty is not listed. -/
def base3_14989 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {2, 5}, {3, 4}, {4, 5}, {0, 2, 5}, {3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_14989_nz : NeZero base3_14989.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_14989_U : List (Fin base3_14989.n × Fin base3_14989.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_14989_unknowns : base3_14989.unknownList = base3_14989_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_14989_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 4), 1),
    (.pos (.floor {2} [0, 3]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {2, 3} [0, 3, 4, 8]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 10]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 2), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.pair 2 4 (none : Option (Fin 14))), 1), (.pos (.pair 2 6 (none : Option (Fin 14))), 1), (.pos (.sees 0 5 [6, 9, 11, 12, 13]), 2),
    (.pos (.sees 2 2 [3, 8, 9, 12]), 1), (.pos (.sees 2 4 [5, 10, 11, 13]), 1), (.pos (.sees 4 5 [6, 9, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_14989_leafM : List (List ℕ) :=
  [[], [], [], [9], [], [281], [1073], [151], [], [], [], [], [], [], [14912], [4872], [11296], [14912]]

/-- The masks are those of the entries. -/
theorem base3_14989_leafM_ok : base3_14989_leafM = base3_14989_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_14989_plainE : base3_14989.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_14989_inj : Function.Injective base3_14989.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_14989_ok : Leaf.okPart base3_14989 [] base3_14989_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_14989_chunk0 : Leaf.unkPartM base3_14989_leaf base3_14989_leafM (List.take 32 base3_14989_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_14989_chunk1 : Leaf.unkPartM base3_14989_leaf base3_14989_leafM (List.take 32 (List.drop 32 base3_14989_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_14989_chunk2 : Leaf.unkPartM base3_14989_leaf base3_14989_leafM (List.take 32 (List.drop 64 base3_14989_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_14989_chunk3 : Leaf.unkPartM base3_14989_leaf base3_14989_leafM (List.take 32 (List.drop 96 base3_14989_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_14989_rest : Leaf.restPart base3_14989 base3_14989_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_14989_checked : Leaf.check base3_14989 [] base3_14989_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_14989) (ok := base3_14989_leaf) (chunks := [(List.take 32 base3_14989_U), (List.take 32 (List.drop 32 base3_14989_U)), (List.take 32 (List.drop 64 base3_14989_U)), (List.take 32 (List.drop 96 base3_14989_U))]) base3_14989_ok rfl ?_ base3_14989_leafM_ok ?_ base3_14989_rest
  · rw [base3_14989_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14989_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14989_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14989_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_14989_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 14990. A private group that is empty is not listed. -/
def base3_14990 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 5}, {3, 4}, {0, 2, 5}, {3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_14990_nz : NeZero base3_14990.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_14990_U : List (Fin base3_14990.n × Fin base3_14990.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (11 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (8 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (11 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (9 : Fin 12)), ((3 : Fin 12), (11 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (7 : Fin 12)), ((4 : Fin 12), (8 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (10 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (4 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (8 : Fin 12)), ((7 : Fin 12), (9 : Fin 12)), ((7 : Fin 12), (11 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (2 : Fin 12)), ((8 : Fin 12), (4 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (7 : Fin 12)), ((8 : Fin 12), (9 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (3 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (7 : Fin 12)), ((9 : Fin 12), (8 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (5 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (1 : Fin 12)), ((11 : Fin 12), (2 : Fin 12)), ((11 : Fin 12), (3 : Fin 12)), ((11 : Fin 12), (7 : Fin 12))]

theorem base3_14990_unknowns : base3_14990.unknownList = base3_14990_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_14990_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 5), 1),
    (.pos (.paircap 3 6), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {2, 4} [0, 3, 5]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 9]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7]), 1), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8, 10]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.pair 1 4 (none : Option (Fin 12))), 1), (.pos (.sees 0 3 [4, 9, 11]), 1), (.pos (.sees 0 5 [6, 8, 10, 11]), 1),
    (.pos (.sees 1 4 [5, 9, 11]), 1), (.pos (.sees 5 5 [6, 8, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_14990_leafM : List (List ℕ) :=
  [[], [], [], [], [], [41], [561], [167], [1355], [], [], [], [], [2576], [3392], [2592], [3392]]

/-- The masks are those of the entries. -/
theorem base3_14990_leafM_ok : base3_14990_leafM = base3_14990_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_14990_plainE : base3_14990.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_14990_inj : Function.Injective base3_14990.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_14990_ok : Leaf.okPart base3_14990 [] base3_14990_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_14990_chunk0 : Leaf.unkPartM base3_14990_leaf base3_14990_leafM (List.take 32 base3_14990_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_14990_chunk1 : Leaf.unkPartM base3_14990_leaf base3_14990_leafM (List.take 32 (List.drop 32 base3_14990_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_14990_chunk2 : Leaf.unkPartM base3_14990_leaf base3_14990_leafM (List.take 32 (List.drop 64 base3_14990_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_14990_chunk3 : Leaf.unkPartM base3_14990_leaf base3_14990_leafM (List.take 32 (List.drop 96 base3_14990_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_14990_rest : Leaf.restPart base3_14990 base3_14990_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_14990_checked : Leaf.check base3_14990 [] base3_14990_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_14990) (ok := base3_14990_leaf) (chunks := [(List.take 32 base3_14990_U), (List.take 32 (List.drop 32 base3_14990_U)), (List.take 32 (List.drop 64 base3_14990_U)), (List.take 32 (List.drop 96 base3_14990_U))]) base3_14990_ok rfl ?_ base3_14990_leafM_ok ?_ base3_14990_rest
  · rw [base3_14990_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14990_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14990_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14990_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_14990_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 14991. A private group that is empty is not listed. -/
def base3_14991 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {3, 4}, {3, 5}, {4, 5}, {1, 2, 5}, {3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 2, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_14991_nz : NeZero base3_14991.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_14991_U : List (Fin base3_14991.n × Fin base3_14991.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_14991_unknowns : base3_14991.unknownList = base3_14991_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_14991_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 2), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.paircap 6 9), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3),
    (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 3), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 3), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 8]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8]), 1),
    (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 9]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 9, 10, 11, 13]), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 2 [3, 8, 12]), 1), (.pos (.sees 0 5 [6, 10, 11, 12, 13]), 2),
    (.pos (.sees 1 5 [6, 10, 11, 12, 13]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_14991_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [151], [167], [283], [299], [563], [11889], [], [], [4360], [15424], [15424]]

/-- The masks are those of the entries. -/
theorem base3_14991_leafM_ok : base3_14991_leafM = base3_14991_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_14991_plainE : base3_14991.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_14991_inj : Function.Injective base3_14991.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_14991_ok : Leaf.okPart base3_14991 [] base3_14991_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_14991_chunk0 : Leaf.unkPartM base3_14991_leaf base3_14991_leafM (List.take 32 base3_14991_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_14991_chunk1 : Leaf.unkPartM base3_14991_leaf base3_14991_leafM (List.take 32 (List.drop 32 base3_14991_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_14991_chunk2 : Leaf.unkPartM base3_14991_leaf base3_14991_leafM (List.take 32 (List.drop 64 base3_14991_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_14991_chunk3 : Leaf.unkPartM base3_14991_leaf base3_14991_leafM (List.take 32 (List.drop 96 base3_14991_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_14991_rest : Leaf.restPart base3_14991 base3_14991_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_14991_checked : Leaf.check base3_14991 [] base3_14991_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_14991) (ok := base3_14991_leaf) (chunks := [(List.take 32 base3_14991_U), (List.take 32 (List.drop 32 base3_14991_U)), (List.take 32 (List.drop 64 base3_14991_U)), (List.take 32 (List.drop 96 base3_14991_U))]) base3_14991_ok rfl ?_ base3_14991_leafM_ok ?_ base3_14991_rest
  · rw [base3_14991_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14991_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14991_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14991_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_14991_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 14992. A private group that is empty is not listed. -/
def base3_14992 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {3, 4}, {3, 5}, {4, 5}, {1, 3, 5}, {2, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 2, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_14992_nz : NeZero base3_14992.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_14992_U : List (Fin base3_14992.n × Fin base3_14992.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base3_14992_unknowns : base3_14992.unknownList = base3_14992_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_14992_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.impossibleFloor {0, 2} [0, 1, 3, 8]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1), (.pos (.sees 0 5 [6, 10, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_14992_leafM : List (List ℕ) :=
  [[], [9], [17], [], [], [], [], [], [], [], [], [15424]]

/-- The masks are those of the entries. -/
theorem base3_14992_leafM_ok : base3_14992_leafM = base3_14992_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_14992_plainE : base3_14992.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_14992_inj : Function.Injective base3_14992.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_14992_ok : Leaf.okPart base3_14992 [] base3_14992_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_14992_chunk0 : Leaf.unkPartM base3_14992_leaf base3_14992_leafM (List.take 32 base3_14992_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_14992_chunk1 : Leaf.unkPartM base3_14992_leaf base3_14992_leafM (List.take 32 (List.drop 32 base3_14992_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_14992_chunk2 : Leaf.unkPartM base3_14992_leaf base3_14992_leafM (List.take 32 (List.drop 64 base3_14992_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_14992_chunk3 : Leaf.unkPartM base3_14992_leaf base3_14992_leafM (List.take 32 (List.drop 96 base3_14992_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_14992_rest : Leaf.restPart base3_14992 base3_14992_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_14992_checked : Leaf.check base3_14992 [] base3_14992_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_14992) (ok := base3_14992_leaf) (chunks := [(List.take 32 base3_14992_U), (List.take 32 (List.drop 32 base3_14992_U)), (List.take 32 (List.drop 64 base3_14992_U)), (List.take 32 (List.drop 96 base3_14992_U))]) base3_14992_ok rfl ?_ base3_14992_leafM_ok ?_ base3_14992_rest
  · rw [base3_14992_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14992_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14992_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14992_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_14992_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 14993. A private group that is empty is not listed. -/
def base3_14993 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 2}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 5}, {3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_14993_nz : NeZero base3_14993.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_14993_U : List (Fin base3_14993.n × Fin base3_14993.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base3_14993_unknowns : base3_14993.unknownList = base3_14993_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_14993_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 3), 1), (.pos (.floor {4} [0, 5]), 2),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3), (.pos (.floor {0, 2} [0, 1, 3, 8]), 1), (.pos (.floor {1, 2} [0, 2, 3, 9]), 1),
    (.pos (.floor {2, 3} [0, 3, 4]), 1), (.pos (.floor {2, 4} [0, 3, 5]), 1), (.pos (.impossibleFloor {0, 1, 2} [0, 1, 2, 3, 7, 8, 9]), 3),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2), (.pos (.contact 0 4), 2),
    (.pos (.nosilent 0 7 1 2), 3), (.pos (.nosilent 0 8 1 3), 2), (.pos (.nosilent 0 9 2 3), 2),
    (.pos (.sees 0 5 [6, 11, 12, 13, 14]), 3), (.pos (.sees 3 5 [6, 11, 12, 13, 14]), 1), (.pos (.sees 7 2 [3, 8, 9, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_14993_leafM : List (List ℕ) :=
  [[], [], [33], [], [267], [525], [25], [41], [], [], [], [], [], [], [], [30784], [30784], [8968]]

/-- The masks are those of the entries. -/
theorem base3_14993_leafM_ok : base3_14993_leafM = base3_14993_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_14993_plainE : base3_14993.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_14993_inj : Function.Injective base3_14993.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_14993_ok : Leaf.okPart base3_14993 [] base3_14993_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_14993_chunk0 : Leaf.unkPartM base3_14993_leaf base3_14993_leafM (List.take 32 base3_14993_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_14993_chunk1 : Leaf.unkPartM base3_14993_leaf base3_14993_leafM (List.take 32 (List.drop 32 base3_14993_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_14993_chunk2 : Leaf.unkPartM base3_14993_leaf base3_14993_leafM (List.take 32 (List.drop 64 base3_14993_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_14993_chunk3 : Leaf.unkPartM base3_14993_leaf base3_14993_leafM (List.take 32 (List.drop 96 base3_14993_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_14993_chunk4 : Leaf.unkPartM base3_14993_leaf base3_14993_leafM (List.take 32 (List.drop 128 base3_14993_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_14993_rest : Leaf.restPart base3_14993 base3_14993_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_14993_checked : Leaf.check base3_14993 [] base3_14993_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_14993) (ok := base3_14993_leaf) (chunks := [(List.take 32 base3_14993_U), (List.take 32 (List.drop 32 base3_14993_U)), (List.take 32 (List.drop 64 base3_14993_U)), (List.take 32 (List.drop 96 base3_14993_U)), (List.take 32 (List.drop 128 base3_14993_U))]) base3_14993_ok rfl ?_ base3_14993_leafM_ok ?_ base3_14993_rest
  · rw [base3_14993_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14993_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14993_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14993_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14993_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_14993_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 14994. A private group that is empty is not listed. -/
def base3_14994 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 3}, {4, 5}, {0, 2, 5}, {3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_14994_nz : NeZero base3_14994.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_14994_U : List (Fin base3_14994.n × Fin base3_14994.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_14994_unknowns : base3_14994.unknownList = base3_14994_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_14994_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 4), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3),
    (.pos (.floor {2, 4} [0, 3, 5]), 1), (.pos (.floor {3, 4} [0, 4, 5]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 8, 10]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 10]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1), (.pos (.pair 1 5 (none : Option (Fin 14))), 1),
    (.pos (.nosilent 0 9 2 4), 1), (.pos (.pair 2 5 (none : Option (Fin 14))), 1), (.pos (.sees 0 5 [6, 11, 12, 13]), 3),
    (.pos (.sees 1 5 [6, 11, 12, 13]), 1), (.pos (.sees 2 5 [6, 11, 12, 13]), 1), (.pos (.sees 3 5 [6, 11, 12, 13]), 1),
    (.pos (.sees 4 5 [6, 11, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_14994_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [41], [49], [399], [663], [1307], [1565], [], [], [], [], [], [], [], [], [14400], [14400], [14400], [14400], [14400]]

/-- The masks are those of the entries. -/
theorem base3_14994_leafM_ok : base3_14994_leafM = base3_14994_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_14994_plainE : base3_14994.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_14994_inj : Function.Injective base3_14994.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_14994_ok : Leaf.okPart base3_14994 [] base3_14994_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_14994_chunk0 : Leaf.unkPartM base3_14994_leaf base3_14994_leafM (List.take 32 base3_14994_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_14994_chunk1 : Leaf.unkPartM base3_14994_leaf base3_14994_leafM (List.take 32 (List.drop 32 base3_14994_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_14994_chunk2 : Leaf.unkPartM base3_14994_leaf base3_14994_leafM (List.take 32 (List.drop 64 base3_14994_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_14994_chunk3 : Leaf.unkPartM base3_14994_leaf base3_14994_leafM (List.take 32 (List.drop 96 base3_14994_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_14994_rest : Leaf.restPart base3_14994 base3_14994_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_14994_checked : Leaf.check base3_14994 [] base3_14994_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_14994) (ok := base3_14994_leaf) (chunks := [(List.take 32 base3_14994_U), (List.take 32 (List.drop 32 base3_14994_U)), (List.take 32 (List.drop 64 base3_14994_U)), (List.take 32 (List.drop 96 base3_14994_U))]) base3_14994_ok rfl ?_ base3_14994_leafM_ok ?_ base3_14994_rest
  · rw [base3_14994_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14994_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14994_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14994_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_14994_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 14995. A private group that is empty is not listed. -/
def base3_14995 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 2, 5}, {3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_14995_nz : NeZero base3_14995.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_14995_U : List (Fin base3_14995.n × Fin base3_14995.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15))]

theorem base3_14995_unknowns : base3_14995.unknownList = base3_14995_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_14995_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {0, 2} [0, 1, 3, 8]), 1), (.pos (.floor {2, 3} [0, 3, 4]), 1),
    (.pos (.floor {2, 4} [0, 3, 5, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 2), (.pos (.nosilent 0 8 1 3), 1),
    (.pos (.nosilent 0 9 2 4), 2), (.pos (.sees 0 5 [6, 11, 12, 13, 14]), 2), (.pos (.sees 3 1 [2, 7, 9]), 1),
    (.pos (.sees 3 5 [6, 11, 12, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_14995_leafM : List (List ℕ) :=
  [[], [], [17], [], [267], [25], [1065], [], [], [], [], [], [], [30784], [644], [30784]]

/-- The masks are those of the entries. -/
theorem base3_14995_leafM_ok : base3_14995_leafM = base3_14995_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_14995_plainE : base3_14995.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_14995_inj : Function.Injective base3_14995.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_14995_ok : Leaf.okPart base3_14995 [] base3_14995_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_14995_chunk0 : Leaf.unkPartM base3_14995_leaf base3_14995_leafM (List.take 32 base3_14995_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_14995_chunk1 : Leaf.unkPartM base3_14995_leaf base3_14995_leafM (List.take 32 (List.drop 32 base3_14995_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_14995_chunk2 : Leaf.unkPartM base3_14995_leaf base3_14995_leafM (List.take 32 (List.drop 64 base3_14995_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_14995_chunk3 : Leaf.unkPartM base3_14995_leaf base3_14995_leafM (List.take 32 (List.drop 96 base3_14995_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_14995_chunk4 : Leaf.unkPartM base3_14995_leaf base3_14995_leafM (List.take 32 (List.drop 128 base3_14995_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_14995_rest : Leaf.restPart base3_14995 base3_14995_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_14995_checked : Leaf.check base3_14995 [] base3_14995_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_14995) (ok := base3_14995_leaf) (chunks := [(List.take 32 base3_14995_U), (List.take 32 (List.drop 32 base3_14995_U)), (List.take 32 (List.drop 64 base3_14995_U)), (List.take 32 (List.drop 96 base3_14995_U)), (List.take 32 (List.drop 128 base3_14995_U))]) base3_14995_ok rfl ?_ base3_14995_leafM_ok ?_ base3_14995_rest
  · rw [base3_14995_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14995_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14995_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14995_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14995_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_14995_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 14996. A private group that is empty is not listed. -/
def base3_14996 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 5}, {3, 4}, {4, 5}, {0, 2, 5}, {3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_14996_nz : NeZero base3_14996.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_14996_U : List (Fin base3_14996.n × Fin base3_14996.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15))]

theorem base3_14996_unknowns : base3_14996.unknownList = base3_14996_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_14996_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 4), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {0, 2} [0, 1, 3, 8]), 1), (.pos (.floor {2, 3} [0, 3, 4]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 11]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 8 1 3), 1), (.pos (.pair 1 4 (none : Option (Fin 15))), 1), (.pos (.pair 1 5 (none : Option (Fin 15))), 1),
    (.pos (.nosilent 0 9 2 4), 1), (.pos (.sees 0 5 [6, 10, 12, 13, 14]), 2), (.pos (.sees 1 5 [6, 10, 12, 13, 14]), 1),
    (.pos (.sees 4 5 [6, 10, 12, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_14996_leafM : List (List ℕ) :=
  [[], [], [], [], [267], [25], [2097], [663], [], [], [], [], [], [], [], [], [29760], [29760], [29760]]

/-- The masks are those of the entries. -/
theorem base3_14996_leafM_ok : base3_14996_leafM = base3_14996_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_14996_plainE : base3_14996.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_14996_inj : Function.Injective base3_14996.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_14996_ok : Leaf.okPart base3_14996 [] base3_14996_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_14996_chunk0 : Leaf.unkPartM base3_14996_leaf base3_14996_leafM (List.take 32 base3_14996_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_14996_chunk1 : Leaf.unkPartM base3_14996_leaf base3_14996_leafM (List.take 32 (List.drop 32 base3_14996_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_14996_chunk2 : Leaf.unkPartM base3_14996_leaf base3_14996_leafM (List.take 32 (List.drop 64 base3_14996_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_14996_chunk3 : Leaf.unkPartM base3_14996_leaf base3_14996_leafM (List.take 32 (List.drop 96 base3_14996_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_14996_chunk4 : Leaf.unkPartM base3_14996_leaf base3_14996_leafM (List.take 32 (List.drop 128 base3_14996_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_14996_rest : Leaf.restPart base3_14996 base3_14996_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_14996_checked : Leaf.check base3_14996 [] base3_14996_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_14996) (ok := base3_14996_leaf) (chunks := [(List.take 32 base3_14996_U), (List.take 32 (List.drop 32 base3_14996_U)), (List.take 32 (List.drop 64 base3_14996_U)), (List.take 32 (List.drop 96 base3_14996_U)), (List.take 32 (List.drop 128 base3_14996_U))]) base3_14996_ok rfl ?_ base3_14996_leafM_ok ?_ base3_14996_rest
  · rw [base3_14996_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14996_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14996_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14996_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14996_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_14996_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 14997. A private group that is empty is not listed. -/
def base3_14997 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 5}, {2, 3}, {3, 4}, {4, 5}, {0, 2, 5}, {3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_14997_nz : NeZero base3_14997.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_14997_U : List (Fin base3_14997.n × Fin base3_14997.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (8 : Fin 15))]

theorem base3_14997_unknowns : base3_14997.unknownList = base3_14997_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_14997_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 5), (.pos (.cap 3), 1), (.pos (.cap 4), 2),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 5), (.pos (.floor {0, 2} [0, 1, 3, 8]), 1), (.pos (.floor {0, 3} [0, 1, 4]), 2),
    (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {2, 3} [0, 3, 4, 10]), 3), (.pos (.floor {2, 4} [0, 3, 5]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 11]), 2), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 4),
    (.pos (.contact 0 5), 2), (.pos (.nosilent 0 7 1 2), 5), (.pos (.nosilent 0 8 1 3), 4),
    (.pos (.pair 2 4 (none : Option (Fin 15))), 2), (.pos (.sees 0 5 [6, 9, 12, 13, 14]), 5), (.pos (.sees 3 5 [6, 9, 12, 13, 14]), 1),
    (.pos (.sees 4 5 [6, 9, 12, 13, 14]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_14997_leafM : List (List ℕ) :=
  [[], [], [], [], [267], [19], [13], [1049], [41], [2097], [], [], [], [], [], [], [29248], [29248], [29248]]

/-- The masks are those of the entries. -/
theorem base3_14997_leafM_ok : base3_14997_leafM = base3_14997_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_14997_plainE : base3_14997.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_14997_inj : Function.Injective base3_14997.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_14997_ok : Leaf.okPart base3_14997 [] base3_14997_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_14997_chunk0 : Leaf.unkPartM base3_14997_leaf base3_14997_leafM (List.take 32 base3_14997_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_14997_chunk1 : Leaf.unkPartM base3_14997_leaf base3_14997_leafM (List.take 32 (List.drop 32 base3_14997_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_14997_chunk2 : Leaf.unkPartM base3_14997_leaf base3_14997_leafM (List.take 32 (List.drop 64 base3_14997_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_14997_chunk3 : Leaf.unkPartM base3_14997_leaf base3_14997_leafM (List.take 32 (List.drop 96 base3_14997_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_14997_chunk4 : Leaf.unkPartM base3_14997_leaf base3_14997_leafM (List.take 32 (List.drop 128 base3_14997_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_14997_rest : Leaf.restPart base3_14997 base3_14997_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_14997_checked : Leaf.check base3_14997 [] base3_14997_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_14997) (ok := base3_14997_leaf) (chunks := [(List.take 32 base3_14997_U), (List.take 32 (List.drop 32 base3_14997_U)), (List.take 32 (List.drop 64 base3_14997_U)), (List.take 32 (List.drop 96 base3_14997_U)), (List.take 32 (List.drop 128 base3_14997_U))]) base3_14997_ok rfl ?_ base3_14997_leafM_ok ?_ base3_14997_rest
  · rw [base3_14997_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14997_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14997_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14997_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14997_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_14997_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 14998. A private group that is empty is not listed. -/
def base3_14998 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 5}, {2, 5}, {3, 4}, {0, 2, 5}, {3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_14998_nz : NeZero base3_14998.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_14998_U : List (Fin base3_14998.n × Fin base3_14998.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_14998_unknowns : base3_14998.unknownList = base3_14998_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_14998_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 5), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {3, 4} [0, 4, 5, 11]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 1 3), 1),
    (.pos (.sees 0 5 [6, 9, 10, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_14998_leafM : List (List ℕ) :=
  [[], [], [9], [], [2097], [], [], [], [], [13888]]

/-- The masks are those of the entries. -/
theorem base3_14998_leafM_ok : base3_14998_leafM = base3_14998_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_14998_plainE : base3_14998.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_14998_inj : Function.Injective base3_14998.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_14998_ok : Leaf.okPart base3_14998 [] base3_14998_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_14998_chunk0 : Leaf.unkPartM base3_14998_leaf base3_14998_leafM (List.take 32 base3_14998_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_14998_chunk1 : Leaf.unkPartM base3_14998_leaf base3_14998_leafM (List.take 32 (List.drop 32 base3_14998_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_14998_chunk2 : Leaf.unkPartM base3_14998_leaf base3_14998_leafM (List.take 32 (List.drop 64 base3_14998_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_14998_chunk3 : Leaf.unkPartM base3_14998_leaf base3_14998_leafM (List.take 32 (List.drop 96 base3_14998_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_14998_rest : Leaf.restPart base3_14998 base3_14998_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_14998_checked : Leaf.check base3_14998 [] base3_14998_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_14998) (ok := base3_14998_leaf) (chunks := [(List.take 32 base3_14998_U), (List.take 32 (List.drop 32 base3_14998_U)), (List.take 32 (List.drop 64 base3_14998_U)), (List.take 32 (List.drop 96 base3_14998_U))]) base3_14998_ok rfl ?_ base3_14998_leafM_ok ?_ base3_14998_rest
  · rw [base3_14998_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14998_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14998_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14998_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_14998_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 14999. A private group that is empty is not listed. -/
def base3_14999 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {0, 3}, {2, 3}, {4, 5}, {1, 2, 5}, {3, 4, 5}],
   [7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_14999_nz : NeZero base3_14999.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_14999_U : List (Fin base3_14999.n × Fin base3_14999.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (8 : Fin 14))]

theorem base3_14999_unknowns : base3_14999.unknownList = base3_14999_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_14999_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 4), 1),
    (.pos (.cap 9), 1), (.pos (.paircap 5 6), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2),
    (.pos (.floor {0, 4} [0, 1, 5]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 8, 9, 10]), 1),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 13]), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 9 1 4), 1), (.pos (.sees 0 2 [3, 8, 10, 12]), 1), (.pos (.sees 0 5 [6, 11, 12, 13]), 1),
    (.pos (.sees 1 5 [6, 11, 12, 13]), 1), (.pos (.sees 9 4 [5, 11, 13]), 1), (.pos (.sees 12 3 [4, 9, 10, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_14999_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [35], [663], [1819], [10353], [], [], [], [5384], [14400], [14400], [10272], [9744]]

/-- The masks are those of the entries. -/
theorem base3_14999_leafM_ok : base3_14999_leafM = base3_14999_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_14999_plainE : base3_14999.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_14999_inj : Function.Injective base3_14999.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_14999_ok : Leaf.okPart base3_14999 [] base3_14999_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_14999_chunk0 : Leaf.unkPartM base3_14999_leaf base3_14999_leafM (List.take 32 base3_14999_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_14999_chunk1 : Leaf.unkPartM base3_14999_leaf base3_14999_leafM (List.take 32 (List.drop 32 base3_14999_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_14999_chunk2 : Leaf.unkPartM base3_14999_leaf base3_14999_leafM (List.take 32 (List.drop 64 base3_14999_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_14999_chunk3 : Leaf.unkPartM base3_14999_leaf base3_14999_leafM (List.take 32 (List.drop 96 base3_14999_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_14999_rest : Leaf.restPart base3_14999 base3_14999_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_14999_checked : Leaf.check base3_14999 [] base3_14999_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_14999) (ok := base3_14999_leaf) (chunks := [(List.take 32 base3_14999_U), (List.take 32 (List.drop 32 base3_14999_U)), (List.take 32 (List.drop 64 base3_14999_U)), (List.take 32 (List.drop 96 base3_14999_U))]) base3_14999_ok rfl ?_ base3_14999_leafM_ok ?_ base3_14999_rest
  · rw [base3_14999_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14999_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14999_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_14999_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base3_14999_chunk3

end Erdos151
