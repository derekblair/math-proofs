import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 220 to 239 of the count triple (8, 17, 36) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 220. A private group that is empty is not listed. -/
def base1_0220 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 3}, {1, 4}, {2, 3}, {2, 5}, {3, 5}, {4, 5}, {0, 2, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0220_nz : NeZero base1_0220.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0220_U : List (Fin base1_0220.n × Fin base1_0220.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (14 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (12 : Fin 15))]

theorem base1_0220_unknowns : base1_0220.unknownList = base1_0220_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0220_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.paircap 8 11), 1),
    (.pos (.floor {1} [0, 2]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1),
    (.pos (.floor {2, 3} [0, 3, 4, 10]), 1), (.pos (.floor {3, 5} [0, 4, 6, 12]), 1), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 2), (.pos (.pair 1 4 (none : Option (Fin 15))), 1),
    (.pos (.nosilent 0 8 2 4), 1), (.pos (.sees 0 2 [3, 10, 11, 14]), 1), (.pos (.sees 0 4 [5, 9, 13, 14]), 1),
    (.pos (.sees 0 5 [6, 11, 12, 13]), 1), (.pos (.sees 4 4 [5, 9, 13, 14]), 1), (.pos (.sees 11 3 [4, 8, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0220_leafM : List (List ℕ) :=
  [[], [], [], [5], [], [277], [1049], [4177], [], [], [], [], [], [19464], [25120], [14400], [25120], [5392]]

/-- The masks are those of the entries. -/
theorem base1_0220_leafM_ok : base1_0220_leafM = base1_0220_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0220_plainE : base1_0220.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0220_inj : Function.Injective base1_0220.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0220_ok : Leaf.okPart base1_0220 [] base1_0220_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0220_chunk0 : Leaf.unkPartM base1_0220_leaf base1_0220_leafM (List.take 32 base1_0220_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0220_chunk1 : Leaf.unkPartM base1_0220_leaf base1_0220_leafM (List.take 32 (List.drop 32 base1_0220_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0220_chunk2 : Leaf.unkPartM base1_0220_leaf base1_0220_leafM (List.take 32 (List.drop 64 base1_0220_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0220_chunk3 : Leaf.unkPartM base1_0220_leaf base1_0220_leafM (List.take 32 (List.drop 96 base1_0220_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0220_chunk4 : Leaf.unkPartM base1_0220_leaf base1_0220_leafM (List.take 32 (List.drop 128 base1_0220_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0220_rest : Leaf.restPart base1_0220 base1_0220_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0220_checked : Leaf.check base1_0220 [] base1_0220_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0220) (ok := base1_0220_leaf) (chunks := [(List.take 32 base1_0220_U), (List.take 32 (List.drop 32 base1_0220_U)), (List.take 32 (List.drop 64 base1_0220_U)), (List.take 32 (List.drop 96 base1_0220_U)), (List.take 32 (List.drop 128 base1_0220_U))]) base1_0220_ok rfl ?_ base1_0220_leafM_ok ?_ base1_0220_rest
  · rw [base1_0220_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0220_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0220_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0220_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0220_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0220_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 221. A private group that is empty is not listed. -/
def base1_0221 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 3}, {1, 4}, {2, 4}, {2, 5}, {3, 5}, {4, 5}, {0, 2, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0221_nz : NeZero base1_0221.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0221_U : List (Fin base1_0221.n × Fin base1_0221.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (14 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (12 : Fin 15))]

theorem base1_0221_unknowns : base1_0221.unknownList = base1_0221_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0221_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 6), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2),
    (.pos (.floor {2, 5} [0, 3, 6, 11]), 2), (.pos (.floor {3, 5} [0, 4, 6, 12]), 2), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 2), (.pos (.nosilent 0 7 1 2), 2), (.pos (.pair 1 6 (none : Option (Fin 15))), 1),
    (.pos (.nosilent 0 8 2 4), 2), (.pos (.pair 2 6 (none : Option (Fin 15))), 1), (.pos (.pair 5 6 (some 13 : Option (Fin 15))), 1),
    (.pos (.sees 0 4 [5, 9, 10, 13, 14]), 2), (.pos (.sees 6 0 [1, 7, 14]), 1), (.pos (.sees 6 1 [2, 7, 8, 9]), 1),
    (.pos (.sees 6 4 [5, 9, 10, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0221_leafM : List (List ℕ) :=
  [[], [], [], [2121], [4177], [], [], [], [], [], [], [], [26144], [16514], [900], [26144]]

/-- The masks are those of the entries. -/
theorem base1_0221_leafM_ok : base1_0221_leafM = base1_0221_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0221_plainE : base1_0221.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0221_inj : Function.Injective base1_0221.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0221_ok : Leaf.okPart base1_0221 [] base1_0221_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0221_chunk0 : Leaf.unkPartM base1_0221_leaf base1_0221_leafM (List.take 32 base1_0221_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0221_chunk1 : Leaf.unkPartM base1_0221_leaf base1_0221_leafM (List.take 32 (List.drop 32 base1_0221_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0221_chunk2 : Leaf.unkPartM base1_0221_leaf base1_0221_leafM (List.take 32 (List.drop 64 base1_0221_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0221_chunk3 : Leaf.unkPartM base1_0221_leaf base1_0221_leafM (List.take 32 (List.drop 96 base1_0221_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0221_chunk4 : Leaf.unkPartM base1_0221_leaf base1_0221_leafM (List.take 32 (List.drop 128 base1_0221_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0221_rest : Leaf.restPart base1_0221 base1_0221_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0221_checked : Leaf.check base1_0221 [] base1_0221_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0221) (ok := base1_0221_leaf) (chunks := [(List.take 32 base1_0221_U), (List.take 32 (List.drop 32 base1_0221_U)), (List.take 32 (List.drop 64 base1_0221_U)), (List.take 32 (List.drop 96 base1_0221_U)), (List.take 32 (List.drop 128 base1_0221_U))]) base1_0221_ok rfl ?_ base1_0221_leafM_ok ?_ base1_0221_rest
  · rw [base1_0221_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0221_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0221_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0221_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0221_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0221_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 222. A private group that is empty is not listed. -/
def base1_0222 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 3}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 2, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0222_nz : NeZero base1_0222.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0222_U : List (Fin base1_0222.n × Fin base1_0222.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (14 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (12 : Fin 15))]

theorem base1_0222_unknowns : base1_0222.unknownList = base1_0222_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0222_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 6), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2),
    (.pos (.floor {2, 5} [0, 3, 6, 10]), 2), (.pos (.floor {3, 5} [0, 4, 6, 12]), 2), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 2), (.pos (.nosilent 0 7 1 2), 2), (.pos (.pair 1 6 (none : Option (Fin 15))), 1),
    (.pos (.nosilent 0 8 2 4), 2), (.pos (.pair 2 6 (none : Option (Fin 15))), 1), (.pos (.pair 5 6 (some 13 : Option (Fin 15))), 1),
    (.pos (.sees 0 4 [5, 9, 11, 13, 14]), 2), (.pos (.sees 6 0 [1, 7, 14]), 1), (.pos (.sees 6 1 [2, 7, 8, 9]), 1),
    (.pos (.sees 6 4 [5, 9, 11, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0222_leafM : List (List ℕ) :=
  [[], [], [], [1097], [4177], [], [], [], [], [], [], [], [27168], [16514], [900], [27168]]

/-- The masks are those of the entries. -/
theorem base1_0222_leafM_ok : base1_0222_leafM = base1_0222_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0222_plainE : base1_0222.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0222_inj : Function.Injective base1_0222.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0222_ok : Leaf.okPart base1_0222 [] base1_0222_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0222_chunk0 : Leaf.unkPartM base1_0222_leaf base1_0222_leafM (List.take 32 base1_0222_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0222_chunk1 : Leaf.unkPartM base1_0222_leaf base1_0222_leafM (List.take 32 (List.drop 32 base1_0222_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0222_chunk2 : Leaf.unkPartM base1_0222_leaf base1_0222_leafM (List.take 32 (List.drop 64 base1_0222_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0222_chunk3 : Leaf.unkPartM base1_0222_leaf base1_0222_leafM (List.take 32 (List.drop 96 base1_0222_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0222_chunk4 : Leaf.unkPartM base1_0222_leaf base1_0222_leafM (List.take 32 (List.drop 128 base1_0222_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0222_rest : Leaf.restPart base1_0222 base1_0222_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0222_checked : Leaf.check base1_0222 [] base1_0222_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0222) (ok := base1_0222_leaf) (chunks := [(List.take 32 base1_0222_U), (List.take 32 (List.drop 32 base1_0222_U)), (List.take 32 (List.drop 64 base1_0222_U)), (List.take 32 (List.drop 96 base1_0222_U)), (List.take 32 (List.drop 128 base1_0222_U))]) base1_0222_ok rfl ?_ base1_0222_leafM_ok ?_ base1_0222_rest
  · rw [base1_0222_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0222_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0222_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0222_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0222_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0222_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 223. A private group that is empty is not listed. -/
def base1_0223 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 3}, {1, 5}, {2, 3}, {4, 5}, {0, 2, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 2, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0223_nz : NeZero base1_0223.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0223_U : List (Fin base1_0223.n × Fin base1_0223.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base1_0223_unknowns : base1_0223.unknownList = base1_0223_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0223_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 4), 1),
    (.pos (.cap 8), 1), (.pos (.paircap 5 6), 2), (.pos (.paircap 5 9), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.impossibleFloor {2, 3} [0, 3, 4, 10]), 2), (.pos (.floor {4, 5} [0, 5, 6, 11]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 10]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 11]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 8 2 4), 1), (.pos (.pair 4 5 (none : Option (Fin 13))), 1), (.pos (.sees 0 2 [3, 10, 12]), 1),
    (.pos (.sees 4 5 [6, 9, 11]), 1), (.pos (.sees 8 5 [6, 9, 11]), 1), (.pos (.sees 12 3 [4, 8, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0223_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [2145], [407], [1309], [2661], [], [], [], [], [], [5128], [2624], [2624], [1296]]

/-- The masks are those of the entries. -/
theorem base1_0223_leafM_ok : base1_0223_leafM = base1_0223_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0223_plainE : base1_0223.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0223_inj : Function.Injective base1_0223.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0223_ok : Leaf.okPart base1_0223 [] base1_0223_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0223_chunk0 : Leaf.unkPartM base1_0223_leaf base1_0223_leafM (List.take 32 base1_0223_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0223_chunk1 : Leaf.unkPartM base1_0223_leaf base1_0223_leafM (List.take 32 (List.drop 32 base1_0223_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0223_chunk2 : Leaf.unkPartM base1_0223_leaf base1_0223_leafM (List.take 32 (List.drop 64 base1_0223_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0223_chunk3 : Leaf.unkPartM base1_0223_leaf base1_0223_leafM (List.take 32 (List.drop 96 base1_0223_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0223_rest : Leaf.restPart base1_0223 base1_0223_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0223_checked : Leaf.check base1_0223 [] base1_0223_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0223) (ok := base1_0223_leaf) (chunks := [(List.take 32 base1_0223_U), (List.take 32 (List.drop 32 base1_0223_U)), (List.take 32 (List.drop 64 base1_0223_U)), (List.take 32 (List.drop 96 base1_0223_U))]) base1_0223_ok rfl ?_ base1_0223_leafM_ok ?_ base1_0223_rest
  · rw [base1_0223_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0223_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0223_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0223_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0223_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 224. A private group that is empty is not listed. -/
def base1_0224 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 3}, {1, 5}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 2, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0224_nz : NeZero base1_0224.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0224_U : List (Fin base1_0224.n × Fin base1_0224.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((12 : Fin 15), (14 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (12 : Fin 15))]

theorem base1_0224_unknowns : base1_0224.unknownList = base1_0224_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0224_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 1), (.pos (.cap 4), 2),
    (.pos (.cap 8), 1), (.pos (.floor {1} [0, 2]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3),
    (.pos (.floor {2, 3} [0, 3, 4, 10]), 1), (.pos (.floor {3, 5} [0, 4, 6, 12]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8]), 1),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 10]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 9, 12]), 1), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 2), (.pos (.pair 1 4 (none : Option (Fin 15))), 1),
    (.pos (.nosilent 0 8 2 4), 1), (.pos (.sees 0 2 [3, 10, 11, 14]), 1), (.pos (.sees 0 4 [5, 11, 13, 14]), 2),
    (.pos (.sees 0 5 [6, 9, 12, 13]), 1), (.pos (.sees 2 4 [5, 11, 13, 14]), 1), (.pos (.sees 4 4 [5, 11, 13, 14]), 2),
    (.pos (.sees 8 4 [5, 11, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0224_leafM : List (List ℕ) :=
  [[], [], [], [], [5], [], [1049], [4177], [407], [1309], [4949], [], [], [], [], [], [19464], [26656], [12864], [26656], [26656], [26656]]

/-- The masks are those of the entries. -/
theorem base1_0224_leafM_ok : base1_0224_leafM = base1_0224_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0224_plainE : base1_0224.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0224_inj : Function.Injective base1_0224.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0224_ok : Leaf.okPart base1_0224 [] base1_0224_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0224_chunk0 : Leaf.unkPartM base1_0224_leaf base1_0224_leafM (List.take 32 base1_0224_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0224_chunk1 : Leaf.unkPartM base1_0224_leaf base1_0224_leafM (List.take 32 (List.drop 32 base1_0224_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0224_chunk2 : Leaf.unkPartM base1_0224_leaf base1_0224_leafM (List.take 32 (List.drop 64 base1_0224_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0224_chunk3 : Leaf.unkPartM base1_0224_leaf base1_0224_leafM (List.take 32 (List.drop 96 base1_0224_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0224_chunk4 : Leaf.unkPartM base1_0224_leaf base1_0224_leafM (List.take 32 (List.drop 128 base1_0224_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0224_rest : Leaf.restPart base1_0224 base1_0224_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0224_checked : Leaf.check base1_0224 [] base1_0224_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0224) (ok := base1_0224_leaf) (chunks := [(List.take 32 base1_0224_U), (List.take 32 (List.drop 32 base1_0224_U)), (List.take 32 (List.drop 64 base1_0224_U)), (List.take 32 (List.drop 96 base1_0224_U)), (List.take 32 (List.drop 128 base1_0224_U))]) base1_0224_ok rfl ?_ base1_0224_leafM_ok ?_ base1_0224_rest
  · rw [base1_0224_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0224_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0224_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0224_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0224_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0224_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 225. A private group that is empty is not listed. -/
def base1_0225 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 3}, {1, 5}, {2, 3}, {2, 5}, {3, 4}, {4, 5}, {0, 2, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0225_nz : NeZero base1_0225.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0225_U : List (Fin base1_0225.n × Fin base1_0225.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base1_0225_unknowns : base1_0225.unknownList = base1_0225_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0225_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.floor {1} [0, 2]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1), (.pos (.floor {2, 3} [0, 3, 4, 10]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 12]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 6), 1),
    (.pos (.nosilent 0 7 1 2), 2), (.pos (.nosilent 0 8 2 4), 1), (.pos (.sees 0 2 [3, 10, 11, 14]), 1),
    (.pos (.sees 0 4 [5, 12, 13, 14]), 1), (.pos (.sees 0 5 [6, 9, 11, 13]), 1), (.pos (.sees 4 0 [1, 7, 14]), 1),
    (.pos (.sees 4 5 [6, 9, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0225_leafM : List (List ℕ) :=
  [[], [], [5], [], [277], [1049], [4145], [], [], [], [], [19464], [28704], [10816], [16514], [10816]]

/-- The masks are those of the entries. -/
theorem base1_0225_leafM_ok : base1_0225_leafM = base1_0225_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0225_plainE : base1_0225.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0225_inj : Function.Injective base1_0225.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0225_ok : Leaf.okPart base1_0225 [] base1_0225_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0225_chunk0 : Leaf.unkPartM base1_0225_leaf base1_0225_leafM (List.take 32 base1_0225_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0225_chunk1 : Leaf.unkPartM base1_0225_leaf base1_0225_leafM (List.take 32 (List.drop 32 base1_0225_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0225_chunk2 : Leaf.unkPartM base1_0225_leaf base1_0225_leafM (List.take 32 (List.drop 64 base1_0225_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0225_chunk3 : Leaf.unkPartM base1_0225_leaf base1_0225_leafM (List.take 32 (List.drop 96 base1_0225_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0225_chunk4 : Leaf.unkPartM base1_0225_leaf base1_0225_leafM (List.take 32 (List.drop 128 base1_0225_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0225_rest : Leaf.restPart base1_0225 base1_0225_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0225_checked : Leaf.check base1_0225 [] base1_0225_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0225) (ok := base1_0225_leaf) (chunks := [(List.take 32 base1_0225_U), (List.take 32 (List.drop 32 base1_0225_U)), (List.take 32 (List.drop 64 base1_0225_U)), (List.take 32 (List.drop 96 base1_0225_U)), (List.take 32 (List.drop 128 base1_0225_U))]) base1_0225_ok rfl ?_ base1_0225_leafM_ok ?_ base1_0225_rest
  · rw [base1_0225_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0225_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0225_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0225_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0225_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0225_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 226. A private group that is empty is not listed. -/
def base1_0226 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 3}, {1, 5}, {2, 4}, {3, 5}, {4, 5}, {0, 2, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0226_nz : NeZero base1_0226.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0226_U : List (Fin base1_0226.n × Fin base1_0226.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (11 : Fin 14))]

theorem base1_0226_unknowns : base1_0226.unknownList = base1_0226_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0226_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 2), 1), (.pos (.cap 4), 1),
    (.pos (.cap 8), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8]), 1),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 9, 11]), 1), (.pos (.contact 0 3), 1), (.pos (.pair 2 3 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 4 [5, 10, 12, 13]), 1), (.pos (.sees 2 4 [5, 10, 12, 13]), 1), (.pos (.sees 4 2 [3, 10, 13]), 1),
    (.pos (.sees 8 2 [3, 10, 13]), 1), (.pos (.sees 12 3 [4, 8, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0226_leafM : List (List ℕ) :=
  [[], [], [], [], [], [407], [2901], [], [], [13344], [13344], [9224], [9224], [2320]]

/-- The masks are those of the entries. -/
theorem base1_0226_leafM_ok : base1_0226_leafM = base1_0226_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0226_plainE : base1_0226.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0226_inj : Function.Injective base1_0226.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0226_ok : Leaf.okPart base1_0226 [] base1_0226_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0226_chunk0 : Leaf.unkPartM base1_0226_leaf base1_0226_leafM (List.take 32 base1_0226_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0226_chunk1 : Leaf.unkPartM base1_0226_leaf base1_0226_leafM (List.take 32 (List.drop 32 base1_0226_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0226_chunk2 : Leaf.unkPartM base1_0226_leaf base1_0226_leafM (List.take 32 (List.drop 64 base1_0226_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0226_chunk3 : Leaf.unkPartM base1_0226_leaf base1_0226_leafM (List.take 32 (List.drop 96 base1_0226_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0226_chunk4 : Leaf.unkPartM base1_0226_leaf base1_0226_leafM (List.take 32 (List.drop 128 base1_0226_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0226_rest : Leaf.restPart base1_0226 base1_0226_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0226_checked : Leaf.check base1_0226 [] base1_0226_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0226) (ok := base1_0226_leaf) (chunks := [(List.take 32 base1_0226_U), (List.take 32 (List.drop 32 base1_0226_U)), (List.take 32 (List.drop 64 base1_0226_U)), (List.take 32 (List.drop 96 base1_0226_U)), (List.take 32 (List.drop 128 base1_0226_U))]) base1_0226_ok rfl ?_ base1_0226_leafM_ok ?_ base1_0226_rest
  · rw [base1_0226_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0226_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0226_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0226_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0226_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0226_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 227. A private group that is empty is not listed. -/
def base1_0227 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 3}, {1, 5}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0227_nz : NeZero base1_0227.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0227_U : List (Fin base1_0227.n × Fin base1_0227.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (8 : Fin 16)), ((1 : Fin 16), (9 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (10 : Fin 16)), ((2 : Fin 16), (11 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (7 : Fin 16)), ((3 : Fin 16), (8 : Fin 16)), ((3 : Fin 16), (9 : Fin 16)), ((3 : Fin 16), (12 : Fin 16)), ((3 : Fin 16), (13 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (9 : Fin 16)), ((4 : Fin 16), (10 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (14 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (8 : Fin 16)), ((5 : Fin 16), (9 : Fin 16)), ((5 : Fin 16), (11 : Fin 16)), ((5 : Fin 16), (13 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (12 : Fin 16)), ((6 : Fin 16), (15 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (3 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (10 : Fin 16)), ((7 : Fin 16), (11 : Fin 16)), ((7 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (1 : Fin 16)), ((8 : Fin 16), (3 : Fin 16)), ((8 : Fin 16), (5 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (10 : Fin 16)), ((8 : Fin 16), (11 : Fin 16)), ((8 : Fin 16), (14 : Fin 16)), ((8 : Fin 16), (15 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (1 : Fin 16)), ((9 : Fin 16), (3 : Fin 16)), ((9 : Fin 16), (4 : Fin 16)), ((9 : Fin 16), (5 : Fin 16)), ((9 : Fin 16), (10 : Fin 16)), ((9 : Fin 16), (12 : Fin 16)), ((9 : Fin 16), (15 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (2 : Fin 16)), ((10 : Fin 16), (4 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (7 : Fin 16)), ((10 : Fin 16), (8 : Fin 16)), ((10 : Fin 16), (9 : Fin 16)), ((10 : Fin 16), (13 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (2 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (5 : Fin 16)), ((11 : Fin 16), (7 : Fin 16)), ((11 : Fin 16), (8 : Fin 16)), ((11 : Fin 16), (12 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (3 : Fin 16)), ((12 : Fin 16), (6 : Fin 16)), ((12 : Fin 16), (7 : Fin 16)), ((12 : Fin 16), (9 : Fin 16)), ((12 : Fin 16), (11 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (3 : Fin 16)), ((13 : Fin 16), (5 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (10 : Fin 16)), ((13 : Fin 16), (15 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (4 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (8 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (6 : Fin 16)), ((15 : Fin 16), (8 : Fin 16)), ((15 : Fin 16), (9 : Fin 16)), ((15 : Fin 16), (13 : Fin 16))]

theorem base1_0227_unknowns : base1_0227.unknownList = base1_0227_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0227_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 4), 1),
    (.pos (.cap 8), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {1, 2} [0, 2, 3]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 12]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 8]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 9, 13]), 1),
    (.pos (.contact 0 1), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 8 2 4), 1),
    (.pos (.sees 0 2 [3, 10, 11, 15]), 1), (.pos (.sees 0 4 [5, 10, 12, 14, 15]), 1), (.pos (.sees 0 5 [6, 9, 11, 13, 14]), 1),
    (.pos (.sees 2 4 [5, 10, 12, 14, 15]), 1), (.pos (.sees 4 2 [3, 10, 11, 15]), 1), (.pos (.sees 8 2 [3, 10, 11, 15]), 1),
    (.pos (.sees 14 3 [4, 8, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0227_leafM : List (List ℕ) :=
  [[], [], [], [], [], [13], [4145], [407], [9045], [], [], [], [35848], [54304], [27200], [54304], [35848], [35848], [12560]]

/-- The masks are those of the entries. -/
theorem base1_0227_leafM_ok : base1_0227_leafM = base1_0227_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0227_plainE : base1_0227.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0227_inj : Function.Injective base1_0227.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0227_ok : Leaf.okPart base1_0227 [] base1_0227_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0227_chunk0 : Leaf.unkPartM base1_0227_leaf base1_0227_leafM (List.take 32 base1_0227_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0227_chunk1 : Leaf.unkPartM base1_0227_leaf base1_0227_leafM (List.take 32 (List.drop 32 base1_0227_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0227_chunk2 : Leaf.unkPartM base1_0227_leaf base1_0227_leafM (List.take 32 (List.drop 64 base1_0227_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0227_chunk3 : Leaf.unkPartM base1_0227_leaf base1_0227_leafM (List.take 32 (List.drop 96 base1_0227_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0227_chunk4 : Leaf.unkPartM base1_0227_leaf base1_0227_leafM (List.take 32 (List.drop 128 base1_0227_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base1_0227_chunk5 : Leaf.unkPartM base1_0227_leaf base1_0227_leafM (List.take 32 (List.drop 160 base1_0227_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0227_rest : Leaf.restPart base1_0227 base1_0227_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0227_checked : Leaf.check base1_0227 [] base1_0227_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0227) (ok := base1_0227_leaf) (chunks := [(List.take 32 base1_0227_U), (List.take 32 (List.drop 32 base1_0227_U)), (List.take 32 (List.drop 64 base1_0227_U)), (List.take 32 (List.drop 96 base1_0227_U)), (List.take 32 (List.drop 128 base1_0227_U)), (List.take 32 (List.drop 160 base1_0227_U))]) base1_0227_ok rfl ?_ base1_0227_leafM_ok ?_ base1_0227_rest
  · rw [base1_0227_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0227_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0227_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0227_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0227_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0227_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0227_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 228. A private group that is empty is not listed. -/
def base1_0228 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 3}, {1, 5}, {2, 5}, {3, 4}, {4, 5}, {0, 2, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0228_nz : NeZero base1_0228.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0228_U : List (Fin base1_0228.n × Fin base1_0228.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (8 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (5 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (13 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (8 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base1_0228_unknowns : base1_0228.unknownList = base1_0228_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0228_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.paircap 3 6), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1), (.pos (.floor {2, 3} [0, 3, 4]), 1),
    (.pos (.floor {2, 5} [0, 3, 6, 10]), 1), (.pos (.floor {3, 4} [0, 4, 5, 11]), 1), (.pos (.contact 0 1), 2),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 1 [2, 7, 8, 9]), 1), (.pos (.sees 0 4 [5, 11, 12, 13]), 1),
    (.pos (.sees 0 5 [6, 9, 10, 12]), 1), (.pos (.sees 4 0 [1, 7, 13]), 1), (.pos (.sees 4 5 [6, 9, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0228_leafM : List (List ℕ) :=
  [[], [], [], [], [277], [25], [1097], [2097], [], [], [900], [14368], [5696], [8322], [5696]]

/-- The masks are those of the entries. -/
theorem base1_0228_leafM_ok : base1_0228_leafM = base1_0228_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0228_plainE : base1_0228.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0228_inj : Function.Injective base1_0228.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0228_ok : Leaf.okPart base1_0228 [] base1_0228_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0228_chunk0 : Leaf.unkPartM base1_0228_leaf base1_0228_leafM (List.take 32 base1_0228_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0228_chunk1 : Leaf.unkPartM base1_0228_leaf base1_0228_leafM (List.take 32 (List.drop 32 base1_0228_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0228_chunk2 : Leaf.unkPartM base1_0228_leaf base1_0228_leafM (List.take 32 (List.drop 64 base1_0228_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0228_chunk3 : Leaf.unkPartM base1_0228_leaf base1_0228_leafM (List.take 32 (List.drop 96 base1_0228_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0228_chunk4 : Leaf.unkPartM base1_0228_leaf base1_0228_leafM (List.take 32 (List.drop 128 base1_0228_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0228_rest : Leaf.restPart base1_0228 base1_0228_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0228_checked : Leaf.check base1_0228 [] base1_0228_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0228) (ok := base1_0228_leaf) (chunks := [(List.take 32 base1_0228_U), (List.take 32 (List.drop 32 base1_0228_U)), (List.take 32 (List.drop 64 base1_0228_U)), (List.take 32 (List.drop 96 base1_0228_U)), (List.take 32 (List.drop 128 base1_0228_U))]) base1_0228_ok rfl ?_ base1_0228_leafM_ok ?_ base1_0228_rest
  · rw [base1_0228_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0228_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0228_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0228_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0228_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0228_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 229. A private group that is empty is not listed. -/
def base1_0229 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 4}, {2, 3}, {2, 5}, {3, 5}, {4, 5}, {0, 2, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 2, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0229_nz : NeZero base1_0229.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0229_U : List (Fin base1_0229.n × Fin base1_0229.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (11 : Fin 14))]

theorem base1_0229_unknowns : base1_0229.unknownList = base1_0229_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0229_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 3), 2), (.pos (.cap 4), 2),
    (.pos (.cap 6), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4), (.pos (.floor {2, 3} [0, 3, 4, 9]), 2),
    (.pos (.floor {2, 5} [0, 3, 6, 10]), 2), (.pos (.floor {3, 5} [0, 4, 6, 11]), 2), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9, 10, 11]), 2),
    (.pos (.contact 0 1), 4), (.pos (.contact 0 2), 4), (.pos (.nosilent 0 7 1 2), 4),
    (.pos (.pair 1 4 (none : Option (Fin 14))), 2), (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.pair 2 3 (none : Option (Fin 14))), 2),
    (.pos (.pair 2 4 (none : Option (Fin 14))), 2), (.pos (.pair 5 6 (some 12 : Option (Fin 14))), 1), (.pos (.sees 0 4 [5, 8, 12, 13]), 4),
    (.pos (.sees 3 0 [1, 7, 13]), 2), (.pos (.sees 3 4 [5, 8, 12, 13]), 2), (.pos (.sees 4 4 [5, 8, 12, 13]), 2),
    (.pos (.sees 6 0 [1, 7, 13]), 1), (.pos (.sees 6 1 [2, 7, 8]), 1), (.pos (.sees 6 4 [5, 8, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0229_leafM : List (List ℕ) :=
  [[], [], [], [], [], [537], [1097], [2129], [3673], [], [], [], [], [], [], [], [], [12576], [8322], [12576], [12576], [8322], [388], [12576]]

/-- The masks are those of the entries. -/
theorem base1_0229_leafM_ok : base1_0229_leafM = base1_0229_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0229_plainE : base1_0229.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0229_inj : Function.Injective base1_0229.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0229_ok : Leaf.okPart base1_0229 [] base1_0229_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0229_chunk0 : Leaf.unkPartM base1_0229_leaf base1_0229_leafM (List.take 32 base1_0229_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0229_chunk1 : Leaf.unkPartM base1_0229_leaf base1_0229_leafM (List.take 32 (List.drop 32 base1_0229_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0229_chunk2 : Leaf.unkPartM base1_0229_leaf base1_0229_leafM (List.take 32 (List.drop 64 base1_0229_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0229_chunk3 : Leaf.unkPartM base1_0229_leaf base1_0229_leafM (List.take 32 (List.drop 96 base1_0229_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0229_chunk4 : Leaf.unkPartM base1_0229_leaf base1_0229_leafM (List.take 32 (List.drop 128 base1_0229_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0229_rest : Leaf.restPart base1_0229 base1_0229_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0229_checked : Leaf.check base1_0229 [] base1_0229_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0229) (ok := base1_0229_leaf) (chunks := [(List.take 32 base1_0229_U), (List.take 32 (List.drop 32 base1_0229_U)), (List.take 32 (List.drop 64 base1_0229_U)), (List.take 32 (List.drop 96 base1_0229_U)), (List.take 32 (List.drop 128 base1_0229_U))]) base1_0229_ok rfl ?_ base1_0229_leafM_ok ?_ base1_0229_rest
  · rw [base1_0229_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0229_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0229_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0229_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0229_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0229_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 230. A private group that is empty is not listed. -/
def base1_0230 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 4}, {2, 4}, {2, 5}, {3, 5}, {0, 2, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 2, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0230_nz : NeZero base1_0230.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0230_U : List (Fin base1_0230.n × Fin base1_0230.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base1_0230_unknowns : base1_0230.unknownList = base1_0230_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0230_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 5), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 2), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.cap 6), 2), (.pos (.cap 9), 1), (.pos (.paircap 4 6), 1),
    (.pos (.paircap 4 10), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 5), (.pos (.floor {2, 3} [0, 3, 4]), 1),
    (.pos (.impossibleFloor {3, 5} [0, 4, 6, 11]), 5), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 11]), 1),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 9]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 10]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 11]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 11]), 2), (.pos (.floor {0, 1, 2, 4} [0, 1, 2, 3, 5, 7, 8, 9, 12]), 1), (.pos (.floor {0, 2, 4, 5} [0, 1, 3, 5, 6, 9, 10, 12]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 3),
    (.pos (.pair 1 6 (none : Option (Fin 13))), 1), (.pos (.sees 0 4 [5, 8, 9, 12]), 3), (.pos (.sees 0 5 [6, 10, 11]), 1),
    (.pos (.sees 3 0 [1, 7, 12]), 1), (.pos (.sees 4 4 [5, 8, 9, 12]), 1), (.pos (.sees 5 3 [4, 11]), 1),
    (.pos (.sees 6 1 [2, 7, 8]), 1), (.pos (.sees 6 4 [5, 8, 9, 12]), 1), (.pos (.sees 9 5 [6, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0230_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [25], [], [151], [2131], [813], [1101], [2133], [3161], [5039], [5739], [], [], [], [], [4896], [3136], [4226], [4896], [2064], [388], [4896], [3136]]

/-- The masks are those of the entries. -/
theorem base1_0230_leafM_ok : base1_0230_leafM = base1_0230_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0230_plainE : base1_0230.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0230_inj : Function.Injective base1_0230.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0230_ok : Leaf.okPart base1_0230 [] base1_0230_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0230_chunk0 : Leaf.unkPartM base1_0230_leaf base1_0230_leafM (List.take 32 base1_0230_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0230_chunk1 : Leaf.unkPartM base1_0230_leaf base1_0230_leafM (List.take 32 (List.drop 32 base1_0230_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0230_chunk2 : Leaf.unkPartM base1_0230_leaf base1_0230_leafM (List.take 32 (List.drop 64 base1_0230_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0230_chunk3 : Leaf.unkPartM base1_0230_leaf base1_0230_leafM (List.take 32 (List.drop 96 base1_0230_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0230_rest : Leaf.restPart base1_0230 base1_0230_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0230_checked : Leaf.check base1_0230 [] base1_0230_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0230) (ok := base1_0230_leaf) (chunks := [(List.take 32 base1_0230_U), (List.take 32 (List.drop 32 base1_0230_U)), (List.take 32 (List.drop 64 base1_0230_U)), (List.take 32 (List.drop 96 base1_0230_U))]) base1_0230_ok rfl ?_ base1_0230_leafM_ok ?_ base1_0230_rest
  · rw [base1_0230_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0230_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0230_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0230_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0230_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 231. A private group that is empty is not listed. -/
def base1_0231 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {0, 2, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 2, 2, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0231_nz : NeZero base1_0231.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0231_U : List (Fin base1_0231.n × Fin base1_0231.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base1_0231_unknowns : base1_0231.unknownList = base1_0231_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0231_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 6), 2), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2),
    (.pos (.floor {2, 5} [0, 3, 6, 9]), 2), (.pos (.floor {3, 5} [0, 4, 6, 11]), 2), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 2), (.pos (.nosilent 0 7 1 2), 2), (.pos (.pair 1 6 (none : Option (Fin 13))), 1),
    (.pos (.pair 2 6 (none : Option (Fin 13))), 1), (.pos (.sees 0 4 [5, 8, 10, 12]), 2), (.pos (.sees 6 0 [1, 7, 12]), 1),
    (.pos (.sees 6 1 [2, 7, 8]), 1), (.pos (.sees 6 4 [5, 8, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0231_leafM : List (List ℕ) :=
  [[], [], [], [585], [2129], [], [], [], [], [], [5408], [4226], [388], [5408]]

/-- The masks are those of the entries. -/
theorem base1_0231_leafM_ok : base1_0231_leafM = base1_0231_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0231_plainE : base1_0231.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0231_inj : Function.Injective base1_0231.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0231_ok : Leaf.okPart base1_0231 [] base1_0231_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0231_chunk0 : Leaf.unkPartM base1_0231_leaf base1_0231_leafM (List.take 32 base1_0231_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0231_chunk1 : Leaf.unkPartM base1_0231_leaf base1_0231_leafM (List.take 32 (List.drop 32 base1_0231_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0231_chunk2 : Leaf.unkPartM base1_0231_leaf base1_0231_leafM (List.take 32 (List.drop 64 base1_0231_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0231_chunk3 : Leaf.unkPartM base1_0231_leaf base1_0231_leafM (List.take 32 (List.drop 96 base1_0231_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0231_rest : Leaf.restPart base1_0231 base1_0231_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0231_checked : Leaf.check base1_0231 [] base1_0231_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0231) (ok := base1_0231_leaf) (chunks := [(List.take 32 base1_0231_U), (List.take 32 (List.drop 32 base1_0231_U)), (List.take 32 (List.drop 64 base1_0231_U)), (List.take 32 (List.drop 96 base1_0231_U))]) base1_0231_ok rfl ?_ base1_0231_leafM_ok ?_ base1_0231_rest
  · rw [base1_0231_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0231_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0231_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0231_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0231_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 232. A private group that is empty is not listed. -/
def base1_0232 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 4}, {1, 5}, {2, 3}, {3, 5}, {4, 5}, {0, 2, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 2, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0232_nz : NeZero base1_0232.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0232_U : List (Fin base1_0232.n × Fin base1_0232.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (11 : Fin 14))]

theorem base1_0232_unknowns : base1_0232.unknownList = base1_0232_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0232_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 4), 1),
    (.pos (.cap 6), 1), (.pos (.paircap 3 11), 1), (.pos (.paircap 5 9), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.impossibleFloor {2, 3} [0, 3, 4, 10]), 2), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 8, 9, 12]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 11]), 1),
    (.pos (.contact 0 1), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 2 [3, 10, 13]), 1),
    (.pos (.sees 0 4 [5, 8, 12, 13]), 1), (.pos (.sees 2 2 [3, 10, 13]), 1), (.pos (.sees 4 4 [5, 8, 12, 13]), 1),
    (.pos (.sees 6 0 [1, 7, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0232_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [151], [2645], [4965], [3161], [], [], [9224], [12576], [9224], [12576], [8322]]

/-- The masks are those of the entries. -/
theorem base1_0232_leafM_ok : base1_0232_leafM = base1_0232_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0232_plainE : base1_0232.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0232_inj : Function.Injective base1_0232.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0232_ok : Leaf.okPart base1_0232 [] base1_0232_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0232_chunk0 : Leaf.unkPartM base1_0232_leaf base1_0232_leafM (List.take 32 base1_0232_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0232_chunk1 : Leaf.unkPartM base1_0232_leaf base1_0232_leafM (List.take 32 (List.drop 32 base1_0232_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0232_chunk2 : Leaf.unkPartM base1_0232_leaf base1_0232_leafM (List.take 32 (List.drop 64 base1_0232_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0232_chunk3 : Leaf.unkPartM base1_0232_leaf base1_0232_leafM (List.take 32 (List.drop 96 base1_0232_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0232_chunk4 : Leaf.unkPartM base1_0232_leaf base1_0232_leafM (List.take 32 (List.drop 128 base1_0232_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0232_rest : Leaf.restPart base1_0232 base1_0232_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0232_checked : Leaf.check base1_0232 [] base1_0232_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0232) (ok := base1_0232_leaf) (chunks := [(List.take 32 base1_0232_U), (List.take 32 (List.drop 32 base1_0232_U)), (List.take 32 (List.drop 64 base1_0232_U)), (List.take 32 (List.drop 96 base1_0232_U)), (List.take 32 (List.drop 128 base1_0232_U))]) base1_0232_ok rfl ?_ base1_0232_leafM_ok ?_ base1_0232_rest
  · rw [base1_0232_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0232_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0232_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0232_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0232_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0232_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 233. A private group that is empty is not listed. -/
def base1_0233 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 4}, {1, 5}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 2, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0233_nz : NeZero base1_0233.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0233_U : List (Fin base1_0233.n × Fin base1_0233.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((12 : Fin 15), (14 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (12 : Fin 15))]

theorem base1_0233_unknowns : base1_0233.unknownList = base1_0233_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0233_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 4), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {1, 4} [0, 2, 5, 8]), 1), (.pos (.floor {2, 3} [0, 3, 4, 10]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 12]), 1), (.pos (.contact 0 1), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 2 [3, 10, 11, 14]), 1), (.pos (.sees 0 4 [5, 8, 11, 13, 14]), 1),
    (.pos (.sees 0 5 [6, 9, 12, 13]), 1), (.pos (.sees 2 2 [3, 10, 11, 14]), 1), (.pos (.sees 4 4 [5, 8, 11, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0233_leafM : List (List ℕ) :=
  [[], [], [], [], [293], [1049], [151], [4693], [], [], [19464], [26912], [12864], [19464], [26912]]

/-- The masks are those of the entries. -/
theorem base1_0233_leafM_ok : base1_0233_leafM = base1_0233_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0233_plainE : base1_0233.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0233_inj : Function.Injective base1_0233.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0233_ok : Leaf.okPart base1_0233 [] base1_0233_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0233_chunk0 : Leaf.unkPartM base1_0233_leaf base1_0233_leafM (List.take 32 base1_0233_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0233_chunk1 : Leaf.unkPartM base1_0233_leaf base1_0233_leafM (List.take 32 (List.drop 32 base1_0233_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0233_chunk2 : Leaf.unkPartM base1_0233_leaf base1_0233_leafM (List.take 32 (List.drop 64 base1_0233_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0233_chunk3 : Leaf.unkPartM base1_0233_leaf base1_0233_leafM (List.take 32 (List.drop 96 base1_0233_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0233_chunk4 : Leaf.unkPartM base1_0233_leaf base1_0233_leafM (List.take 32 (List.drop 128 base1_0233_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0233_rest : Leaf.restPart base1_0233 base1_0233_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0233_checked : Leaf.check base1_0233 [] base1_0233_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0233) (ok := base1_0233_leaf) (chunks := [(List.take 32 base1_0233_U), (List.take 32 (List.drop 32 base1_0233_U)), (List.take 32 (List.drop 64 base1_0233_U)), (List.take 32 (List.drop 96 base1_0233_U)), (List.take 32 (List.drop 128 base1_0233_U))]) base1_0233_ok rfl ?_ base1_0233_leafM_ok ?_ base1_0233_rest
  · rw [base1_0233_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0233_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0233_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0233_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0233_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0233_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 234. A private group that is empty is not listed. -/
def base1_0234 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 4}, {1, 5}, {2, 3}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0234_nz : NeZero base1_0234.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0234_U : List (Fin base1_0234.n × Fin base1_0234.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (8 : Fin 16)), ((1 : Fin 16), (9 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (10 : Fin 16)), ((2 : Fin 16), (11 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (7 : Fin 16)), ((3 : Fin 16), (8 : Fin 16)), ((3 : Fin 16), (9 : Fin 16)), ((3 : Fin 16), (12 : Fin 16)), ((3 : Fin 16), (13 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (7 : Fin 16)), ((4 : Fin 16), (8 : Fin 16)), ((4 : Fin 16), (9 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (14 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (9 : Fin 16)), ((5 : Fin 16), (10 : Fin 16)), ((5 : Fin 16), (11 : Fin 16)), ((5 : Fin 16), (13 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (12 : Fin 16)), ((6 : Fin 16), (15 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (3 : Fin 16)), ((7 : Fin 16), (4 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (10 : Fin 16)), ((7 : Fin 16), (11 : Fin 16)), ((7 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (14 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (1 : Fin 16)), ((8 : Fin 16), (3 : Fin 16)), ((8 : Fin 16), (4 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (10 : Fin 16)), ((8 : Fin 16), (11 : Fin 16)), ((8 : Fin 16), (13 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (1 : Fin 16)), ((9 : Fin 16), (3 : Fin 16)), ((9 : Fin 16), (4 : Fin 16)), ((9 : Fin 16), (5 : Fin 16)), ((9 : Fin 16), (10 : Fin 16)), ((9 : Fin 16), (12 : Fin 16)), ((9 : Fin 16), (15 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (2 : Fin 16)), ((10 : Fin 16), (5 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (7 : Fin 16)), ((10 : Fin 16), (8 : Fin 16)), ((10 : Fin 16), (9 : Fin 16)), ((10 : Fin 16), (14 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (2 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (5 : Fin 16)), ((11 : Fin 16), (7 : Fin 16)), ((11 : Fin 16), (8 : Fin 16)), ((11 : Fin 16), (12 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (3 : Fin 16)), ((12 : Fin 16), (6 : Fin 16)), ((12 : Fin 16), (7 : Fin 16)), ((12 : Fin 16), (9 : Fin 16)), ((12 : Fin 16), (11 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (3 : Fin 16)), ((13 : Fin 16), (5 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (8 : Fin 16)), ((13 : Fin 16), (15 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (4 : Fin 16)), ((14 : Fin 16), (7 : Fin 16)), ((14 : Fin 16), (10 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (6 : Fin 16)), ((15 : Fin 16), (9 : Fin 16)), ((15 : Fin 16), (13 : Fin 16))]

theorem base1_0234_unknowns : base1_0234.unknownList = base1_0234_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0234_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 7), (.pos (.cap 1), 1),
    (.pos (.cap 2), 2), (.pos (.cap 3), 2), (.pos (.cap 4), 2),
    (.pos (.cap 5), 1), (.pos (.cap 6), 2), (.pos (.cap 7), 1),
    (.pos (.cap 8), 1), (.pos (.paircap 7 14), 1), (.pos (.paircap 9 10), 1),
    (.pos (.paircap 9 12), 1), (.pos (.paircap 9 15), 1), (.pos (.paircap 10 14), 1),
    (.pos (.paircap 11 12), 1), (.pos (.paircap 13 15), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 7),
    (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {1, 5} [0, 2, 6, 9]), 1), (.pos (.floor {2, 3} [0, 3, 4, 10]), 2),
    (.pos (.floor {2, 5} [0, 3, 6, 11]), 1), (.pos (.floor {3, 4} [0, 4, 5, 12]), 1), (.pos (.floor {3, 5} [0, 4, 6, 13]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9, 11]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 12]), 1),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 13]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 11, 13]), 1), (.pos (.floor {0, 1, 2, 4} [0, 1, 2, 3, 5, 7, 8, 15]), 1),
    (.pos (.contact 0 1), 5), (.pos (.nosilent 0 7 1 2), 4), (.pos (.pair 1 6 (none : Option (Fin 16))), 2),
    (.pos (.nosilent 0 10 3 4), 2), (.pos (.pair 5 6 (some 14 : Option (Fin 16))), 1), (.pos (.sees 0 1 [2, 7, 8, 9]), 1),
    (.pos (.sees 0 2 [3, 10, 11, 15]), 1), (.pos (.sees 0 4 [5, 8, 12, 14, 15]), 4), (.pos (.sees 0 5 [6, 9, 11, 13, 14]), 2),
    (.pos (.sees 3 0 [1, 7, 15]), 1), (.pos (.sees 3 4 [5, 8, 12, 14, 15]), 1), (.pos (.sees 4 0 [1, 7, 15]), 1),
    (.pos (.sees 6 4 [5, 8, 12, 14, 15]), 1), (.pos (.sees 14 1 [2, 7, 8, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0234_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [13], [581], [1049], [2121], [4145], [8273], [151], [2637], [4405], [8789], [11353], [33199], [], [], [], [], [], [900], [35848], [53536], [27200], [32898], [53536], [32898], [53536], [900]]

/-- The masks are those of the entries. -/
theorem base1_0234_leafM_ok : base1_0234_leafM = base1_0234_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0234_plainE : base1_0234.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0234_inj : Function.Injective base1_0234.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0234_ok : Leaf.okPart base1_0234 [] base1_0234_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0234_chunk0 : Leaf.unkPartM base1_0234_leaf base1_0234_leafM (List.take 32 base1_0234_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0234_chunk1 : Leaf.unkPartM base1_0234_leaf base1_0234_leafM (List.take 32 (List.drop 32 base1_0234_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0234_chunk2 : Leaf.unkPartM base1_0234_leaf base1_0234_leafM (List.take 32 (List.drop 64 base1_0234_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0234_chunk3 : Leaf.unkPartM base1_0234_leaf base1_0234_leafM (List.take 32 (List.drop 96 base1_0234_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0234_chunk4 : Leaf.unkPartM base1_0234_leaf base1_0234_leafM (List.take 32 (List.drop 128 base1_0234_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0234_rest : Leaf.restPart base1_0234 base1_0234_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0234_checked : Leaf.check base1_0234 [] base1_0234_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0234) (ok := base1_0234_leaf) (chunks := [(List.take 32 base1_0234_U), (List.take 32 (List.drop 32 base1_0234_U)), (List.take 32 (List.drop 64 base1_0234_U)), (List.take 32 (List.drop 96 base1_0234_U)), (List.take 32 (List.drop 128 base1_0234_U))]) base1_0234_ok rfl ?_ base1_0234_leafM_ok ?_ base1_0234_rest
  · rw [base1_0234_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0234_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0234_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0234_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0234_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0234_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 235. A private group that is empty is not listed. -/
def base1_0235 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 4}, {1, 5}, {2, 4}, {3, 5}, {0, 2, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 2, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0235_nz : NeZero base1_0235.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0235_U : List (Fin base1_0235.n × Fin base1_0235.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base1_0235_unknowns : base1_0235.unknownList = base1_0235_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0235_leaf : List (Row 13 × ℤ) :=
  [
    (.neg (.total), 2), (.pos (.cap 0), 23), (.pos (.cap 1), 8),
    (.pos (.cap 2), 4), (.pos (.cap 3), 4), (.pos (.cap 5), 4),
    (.pos (.cap 6), 16), (.pos (.paircap 4 6), 4), (.pos (.paircap 4 9), 4),
    (.pos (.paircap 7 10), 4), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 23), (.pos (.impossibleFloor {3, 5} [0, 4, 6, 11]), 23),
    (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 9]), 8), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 10, 12]), 4), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 11]), 10),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9]), 4), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11]), 6), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 8, 9]), 4),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11]), 6), (.pos (.floor {0, 1, 2, 4} [0, 1, 2, 3, 5, 7, 8, 10, 12]), 6), (.pos (.contact 0 1), 5),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 9), (.pos (.contact 0 4), 3),
    (.pos (.nosilent 0 7 1 2), 11), (.pos (.pair 1 3 (none : Option (Fin 13))), 4), (.pos (.pair 1 5 (none : Option (Fin 13))), 4),
    (.pos (.pair 1 6 (none : Option (Fin 13))), 6), (.pos (.sees 0 4 [5, 8, 10, 12]), 15), (.pos (.sees 0 5 [6, 9, 11]), 3),
    (.pos (.sees 4 4 [5, 8, 10, 12]), 2), (.pos (.sees 5 3 [4, 11]), 4), (.pos (.sees 5 5 [6, 9, 11]), 2),
    (.pos (.sees 6 0 [1, 7, 12]), 2), (.pos (.sees 6 2 [3, 10, 12]), 12), (.pos (.sees 6 4 [5, 8, 10, 12]), 4),
    (.pos (.sees 7 3 [4, 11]), 2), (.pos (.sees 8 0 [1, 7, 12]), 4), (.pos (.sees 8 5 [6, 9, 11]), 2),
    (.pos (.sees 9 0 [1, 7, 12]), 2), (.pos (.sees 10 5 [6, 9, 11]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0235_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [711], [5163], [2131], [589], [2645], [869], [2137], [5551], [], [], [], [], [], [], [], [], [5408], [2624], [5408], [2064], [2624], [4226], [5128], [5408], [2064], [4226], [2624], [4226], [2624]]

/-- The masks are those of the entries. -/
theorem base1_0235_leafM_ok : base1_0235_leafM = base1_0235_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0235_plainE : base1_0235.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0235_inj : Function.Injective base1_0235.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0235_ok : Leaf.okPart base1_0235 [] base1_0235_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0235_chunk0 : Leaf.unkPartM base1_0235_leaf base1_0235_leafM (List.take 32 base1_0235_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0235_chunk1 : Leaf.unkPartM base1_0235_leaf base1_0235_leafM (List.take 32 (List.drop 32 base1_0235_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0235_chunk2 : Leaf.unkPartM base1_0235_leaf base1_0235_leafM (List.take 32 (List.drop 64 base1_0235_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0235_chunk3 : Leaf.unkPartM base1_0235_leaf base1_0235_leafM (List.take 32 (List.drop 96 base1_0235_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0235_rest : Leaf.restPart base1_0235 base1_0235_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0235_checked : Leaf.check base1_0235 [] base1_0235_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0235) (ok := base1_0235_leaf) (chunks := [(List.take 32 base1_0235_U), (List.take 32 (List.drop 32 base1_0235_U)), (List.take 32 (List.drop 64 base1_0235_U)), (List.take 32 (List.drop 96 base1_0235_U))]) base1_0235_ok rfl ?_ base1_0235_leafM_ok ?_ base1_0235_rest
  · rw [base1_0235_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0235_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0235_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0235_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0235_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 236. A private group that is empty is not listed. -/
def base1_0236 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 4}, {1, 5}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {0, 2, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0236_nz : NeZero base1_0236.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0236_U : List (Fin base1_0236.n × Fin base1_0236.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (14 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (13 : Fin 15))]

theorem base1_0236_unknowns : base1_0236.unknownList = base1_0236_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0236_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 4 [5, 8, 10, 12, 14]), 1), (.pos (.sees 0 5 [6, 9, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0236_leafM : List (List ℕ) :=
  [[], [9], [17], [], [], [], [], [21792], [10816]]

/-- The masks are those of the entries. -/
theorem base1_0236_leafM_ok : base1_0236_leafM = base1_0236_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0236_plainE : base1_0236.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0236_inj : Function.Injective base1_0236.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0236_ok : Leaf.okPart base1_0236 [] base1_0236_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0236_chunk0 : Leaf.unkPartM base1_0236_leaf base1_0236_leafM (List.take 32 base1_0236_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0236_chunk1 : Leaf.unkPartM base1_0236_leaf base1_0236_leafM (List.take 32 (List.drop 32 base1_0236_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0236_chunk2 : Leaf.unkPartM base1_0236_leaf base1_0236_leafM (List.take 32 (List.drop 64 base1_0236_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0236_chunk3 : Leaf.unkPartM base1_0236_leaf base1_0236_leafM (List.take 32 (List.drop 96 base1_0236_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0236_chunk4 : Leaf.unkPartM base1_0236_leaf base1_0236_leafM (List.take 32 (List.drop 128 base1_0236_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0236_rest : Leaf.restPart base1_0236 base1_0236_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0236_checked : Leaf.check base1_0236 [] base1_0236_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0236) (ok := base1_0236_leaf) (chunks := [(List.take 32 base1_0236_U), (List.take 32 (List.drop 32 base1_0236_U)), (List.take 32 (List.drop 64 base1_0236_U)), (List.take 32 (List.drop 96 base1_0236_U)), (List.take 32 (List.drop 128 base1_0236_U))]) base1_0236_ok rfl ?_ base1_0236_leafM_ok ?_ base1_0236_rest
  · rw [base1_0236_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0236_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0236_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0236_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0236_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0236_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 237. A private group that is empty is not listed. -/
def base1_0237 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 4}, {1, 5}, {2, 5}, {3, 4}, {3, 5}, {0, 2, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0237_nz : NeZero base1_0237.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0237_U : List (Fin base1_0237.n × Fin base1_0237.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base1_0237_unknowns : base1_0237.unknownList = base1_0237_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0237_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {2} [0, 3]), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 4 [5, 8, 11, 13]), 1), (.pos (.sees 0 5 [6, 9, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0237_leafM : List (List ℕ) :=
  [[], [9], [17], [], [], [], [], [10528], [5696]]

/-- The masks are those of the entries. -/
theorem base1_0237_leafM_ok : base1_0237_leafM = base1_0237_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0237_plainE : base1_0237.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0237_inj : Function.Injective base1_0237.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0237_ok : Leaf.okPart base1_0237 [] base1_0237_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0237_chunk0 : Leaf.unkPartM base1_0237_leaf base1_0237_leafM (List.take 32 base1_0237_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0237_chunk1 : Leaf.unkPartM base1_0237_leaf base1_0237_leafM (List.take 32 (List.drop 32 base1_0237_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0237_chunk2 : Leaf.unkPartM base1_0237_leaf base1_0237_leafM (List.take 32 (List.drop 64 base1_0237_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0237_chunk3 : Leaf.unkPartM base1_0237_leaf base1_0237_leafM (List.take 32 (List.drop 96 base1_0237_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0237_chunk4 : Leaf.unkPartM base1_0237_leaf base1_0237_leafM (List.take 32 (List.drop 128 base1_0237_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0237_rest : Leaf.restPart base1_0237 base1_0237_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0237_checked : Leaf.check base1_0237 [] base1_0237_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0237) (ok := base1_0237_leaf) (chunks := [(List.take 32 base1_0237_U), (List.take 32 (List.drop 32 base1_0237_U)), (List.take 32 (List.drop 64 base1_0237_U)), (List.take 32 (List.drop 96 base1_0237_U)), (List.take 32 (List.drop 128 base1_0237_U))]) base1_0237_ok rfl ?_ base1_0237_leafM_ok ?_ base1_0237_rest
  · rw [base1_0237_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0237_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0237_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0237_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0237_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0237_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 238. A private group that is empty is not listed. -/
def base1_0238 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 5}, {2, 3}, {3, 4}, {4, 5}, {0, 2, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 2, 2, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0238_nz : NeZero base1_0238.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0238_U : List (Fin base1_0238.n × Fin base1_0238.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (12 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (8 : Fin 13))]

theorem base1_0238_unknowns : base1_0238.unknownList = base1_0238_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0238_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 2 6), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {1, 5} [0, 2, 6, 8]), 1), (.pos (.impossibleFloor {2, 3} [0, 3, 4, 9]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 9 3 4), 1), (.pos (.sees 0 4 [5, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0238_leafM : List (List ℕ) :=
  [[], [], [9], [], [325], [], [], [], [], [], [7200]]

/-- The masks are those of the entries. -/
theorem base1_0238_leafM_ok : base1_0238_leafM = base1_0238_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0238_plainE : base1_0238.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0238_inj : Function.Injective base1_0238.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0238_ok : Leaf.okPart base1_0238 [] base1_0238_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0238_chunk0 : Leaf.unkPartM base1_0238_leaf base1_0238_leafM (List.take 32 base1_0238_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0238_chunk1 : Leaf.unkPartM base1_0238_leaf base1_0238_leafM (List.take 32 (List.drop 32 base1_0238_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0238_chunk2 : Leaf.unkPartM base1_0238_leaf base1_0238_leafM (List.take 32 (List.drop 64 base1_0238_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0238_chunk3 : Leaf.unkPartM base1_0238_leaf base1_0238_leafM (List.take 32 (List.drop 96 base1_0238_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0238_rest : Leaf.restPart base1_0238 base1_0238_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0238_checked : Leaf.check base1_0238 [] base1_0238_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0238) (ok := base1_0238_leaf) (chunks := [(List.take 32 base1_0238_U), (List.take 32 (List.drop 32 base1_0238_U)), (List.take 32 (List.drop 64 base1_0238_U)), (List.take 32 (List.drop 96 base1_0238_U))]) base1_0238_ok rfl ?_ base1_0238_leafM_ok ?_ base1_0238_rest
  · rw [base1_0238_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0238_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0238_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0238_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0238_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 239. A private group that is empty is not listed. -/
def base1_0239 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 5}, {2, 3}, {2, 4}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 4}],
   [8, 4, 3, 3, 3, 2, 2, 1, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base1_0239_nz : NeZero base1_0239.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base1_0239_U : List (Fin base1_0239.n × Fin base1_0239.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (1 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (14 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (2 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (14 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (8 : Fin 15)), ((14 : Fin 15), (12 : Fin 15))]

theorem base1_0239_unknowns : base1_0239.unknownList = base1_0239_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base1_0239_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 5), (.pos (.cap 2), 2), (.pos (.cap 4), 2),
    (.pos (.paircap 2 6), 2), (.pos (.floor {2} [0, 3]), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 5),
    (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {1, 5} [0, 2, 6, 8]), 2), (.pos (.floor {2, 3} [0, 3, 4, 9]), 2),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 2), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 12]), 2), (.pos (.contact 0 1), 3),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 3), (.pos (.pair 2 3 (none : Option (Fin 15))), 1),
    (.pos (.nosilent 0 9 3 4), 1), (.pos (.sees 0 2 [3, 9, 10, 14]), 1), (.pos (.sees 0 3 [4, 9, 11, 12]), 1),
    (.pos (.sees 0 4 [5, 10, 11, 13, 14]), 4), (.pos (.sees 0 5 [6, 8, 12, 13]), 1), (.pos (.sees 2 4 [5, 10, 11, 13, 14]), 2),
    (.pos (.sees 4 4 [5, 10, 11, 13, 14]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base1_0239_leafM : List (List ℕ) :=
  [[], [], [], [], [9], [], [13], [325], [537], [151], [4437], [], [], [], [], [], [17928], [6672], [27680], [12608], [27680], [27680]]

/-- The masks are those of the entries. -/
theorem base1_0239_leafM_ok : base1_0239_leafM = base1_0239_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base1_0239_plainE : base1_0239.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base1_0239_inj : Function.Injective base1_0239.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base1_0239_ok : Leaf.okPart base1_0239 [] base1_0239_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base1_0239_chunk0 : Leaf.unkPartM base1_0239_leaf base1_0239_leafM (List.take 32 base1_0239_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base1_0239_chunk1 : Leaf.unkPartM base1_0239_leaf base1_0239_leafM (List.take 32 (List.drop 32 base1_0239_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base1_0239_chunk2 : Leaf.unkPartM base1_0239_leaf base1_0239_leafM (List.take 32 (List.drop 64 base1_0239_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base1_0239_chunk3 : Leaf.unkPartM base1_0239_leaf base1_0239_leafM (List.take 32 (List.drop 96 base1_0239_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base1_0239_chunk4 : Leaf.unkPartM base1_0239_leaf base1_0239_leafM (List.take 32 (List.drop 128 base1_0239_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base1_0239_rest : Leaf.restPart base1_0239 base1_0239_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base1_0239_checked : Leaf.check base1_0239 [] base1_0239_leaf = true := by
  refine Leaf.check_ofM (cfg := base1_0239) (ok := base1_0239_leaf) (chunks := [(List.take 32 base1_0239_U), (List.take 32 (List.drop 32 base1_0239_U)), (List.take 32 (List.drop 64 base1_0239_U)), (List.take 32 (List.drop 96 base1_0239_U)), (List.take 32 (List.drop 128 base1_0239_U))]) base1_0239_ok rfl ?_ base1_0239_leafM_ok ?_ base1_0239_rest
  · rw [base1_0239_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0239_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0239_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0239_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base1_0239_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base1_0239_chunk4

end Erdos151
