import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 140 to 159 of the count triple (8, 16, 36) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 140. A private group that is empty is not listed. -/
def base0_0140 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 2, 1, 1, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0140_nz : NeZero base0_0140.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0140_U : List (Fin base0_0140.n × Fin base0_0140.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base0_0140_unknowns : base0_0140.unknownList = base0_0140_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0140_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {1} [0, 2]), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.impossibleFloor {1, 2} [0, 2, 3, 9]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 6), 1),
    (.pos (.nosilent 0 9 2 3), 1), (.pos (.sees 0 3 [4, 7, 10, 12]), 1), (.pos (.sees 0 4 [5, 8, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0140_leafM : List (List ℕ) :=
  [[], [5], [9], [], [], [], [], [5264], [10528]]

/-- The masks are those of the entries. -/
theorem base0_0140_leafM_ok : base0_0140_leafM = base0_0140_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0140_plainE : base0_0140.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0140_inj : Function.Injective base0_0140.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0140_ok : Leaf.okPart base0_0140 [] base0_0140_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0140_chunk0 : Leaf.unkPartM base0_0140_leaf base0_0140_leafM (List.take 32 base0_0140_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0140_chunk1 : Leaf.unkPartM base0_0140_leaf base0_0140_leafM (List.take 32 (List.drop 32 base0_0140_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0140_chunk2 : Leaf.unkPartM base0_0140_leaf base0_0140_leafM (List.take 32 (List.drop 64 base0_0140_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0140_chunk3 : Leaf.unkPartM base0_0140_leaf base0_0140_leafM (List.take 32 (List.drop 96 base0_0140_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0140_chunk4 : Leaf.unkPartM base0_0140_leaf base0_0140_leafM (List.take 32 (List.drop 128 base0_0140_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0140_rest : Leaf.restPart base0_0140 base0_0140_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0140_checked : Leaf.check base0_0140 [] base0_0140_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0140) (ok := base0_0140_leaf) (chunks := [(List.take 32 base0_0140_U), (List.take 32 (List.drop 32 base0_0140_U)), (List.take 32 (List.drop 64 base0_0140_U)), (List.take 32 (List.drop 96 base0_0140_U)), (List.take 32 (List.drop 128 base0_0140_U))]) base0_0140_ok rfl ?_ base0_0140_leafM_ok ?_ base0_0140_rest
  · rw [base0_0140_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0140_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0140_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0140_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0140_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0140_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 141. A private group that is empty is not listed. -/
def base0_0141 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 2, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0141_nz : NeZero base0_0141.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0141_U : List (Fin base0_0141.n × Fin base0_0141.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (14 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (10 : Fin 15))]

theorem base0_0141_unknowns : base0_0141.unknownList = base0_0141_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0141_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 11), (.pos (.cap 1), 1), (.pos (.cap 2), 3),
    (.pos (.cap 3), 5), (.pos (.cap 4), 2), (.pos (.cap 5), 2),
    (.pos (.cap 6), 3), (.pos (.cap 12), 1), (.pos (.paircap 10 14), 2),
    (.pos (.paircap 11 12), 1), (.pos (.floor {0, 2} [0, 1, 3]), 3), (.pos (.impossibleFloor {1, 2} [0, 2, 3, 9]), 11),
    (.pos (.floor {2, 5} [0, 3, 6, 11]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 9]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 8, 12]), 2),
    (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 8, 14]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 10]), 2), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9]), 2),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9, 11]), 3), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13]), 2), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 14]), 2),
    (.pos (.floor {0, 1, 3, 5} [0, 1, 2, 4, 6, 7, 10, 13]), 1), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 10, 12, 13, 14]), 2), (.pos (.contact 0 1), 4),
    (.pos (.contact 0 2), 3), (.pos (.nosilent 0 7 1 4), 4), (.pos (.nosilent 0 8 1 5), 4),
    (.pos (.nosilent 0 9 2 3), 3), (.pos (.sees 0 3 [4, 7, 10, 12, 13]), 4), (.pos (.sees 0 4 [5, 8, 12, 14]), 4),
    (.pos (.sees 0 5 [6, 11, 13, 14]), 2), (.pos (.sees 2 0 [1, 7, 8]), 2), (.pos (.sees 2 4 [5, 8, 12, 14]), 1),
    (.pos (.sees 3 0 [1, 7, 8]), 2), (.pos (.sees 3 3 [4, 7, 10, 12, 13]), 3), (.pos (.sees 3 4 [5, 8, 12, 14]), 3),
    (.pos (.sees 6 0 [1, 7, 8]), 2), (.pos (.sees 12 1 [2, 9, 10]), 1), (.pos (.sees 12 5 [6, 11, 13, 14]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0141_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [11], [], [2121], [527], [4531], [16739], [1565], [557], [2637], [10329], [18537], [9431], [29813], [], [], [], [], [], [13456], [20768], [26688], [386], [20768], [386], [13456], [20768], [386], [1540], [26688]]

/-- The masks are those of the entries. -/
theorem base0_0141_leafM_ok : base0_0141_leafM = base0_0141_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0141_plainE : base0_0141.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0141_inj : Function.Injective base0_0141.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0141_ok : Leaf.okPart base0_0141 [] base0_0141_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0141_chunk0 : Leaf.unkPartM base0_0141_leaf base0_0141_leafM (List.take 32 base0_0141_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0141_chunk1 : Leaf.unkPartM base0_0141_leaf base0_0141_leafM (List.take 32 (List.drop 32 base0_0141_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0141_chunk2 : Leaf.unkPartM base0_0141_leaf base0_0141_leafM (List.take 32 (List.drop 64 base0_0141_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0141_chunk3 : Leaf.unkPartM base0_0141_leaf base0_0141_leafM (List.take 32 (List.drop 96 base0_0141_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0141_chunk4 : Leaf.unkPartM base0_0141_leaf base0_0141_leafM (List.take 32 (List.drop 128 base0_0141_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0141_rest : Leaf.restPart base0_0141 base0_0141_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0141_checked : Leaf.check base0_0141 [] base0_0141_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0141) (ok := base0_0141_leaf) (chunks := [(List.take 32 base0_0141_U), (List.take 32 (List.drop 32 base0_0141_U)), (List.take 32 (List.drop 64 base0_0141_U)), (List.take 32 (List.drop 96 base0_0141_U)), (List.take 32 (List.drop 128 base0_0141_U))]) base0_0141_ok rfl ?_ base0_0141_leafM_ok ?_ base0_0141_rest
  · rw [base0_0141_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0141_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0141_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0141_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0141_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0141_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 142. A private group that is empty is not listed. -/
def base0_0142 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 2}, {1, 5}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0142_nz : NeZero base0_0142.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0142_U : List (Fin base0_0142.n × Fin base0_0142.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base0_0142_unknowns : base0_0142.unknownList = base0_0142_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0142_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 10), (.pos (.cap 1), 1), (.pos (.cap 2), 5),
    (.pos (.cap 3), 4), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.cap 6), 6), (.pos (.cap 10), 2), (.pos (.cap 11), 1),
    (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.impossibleFloor {1, 2} [0, 2, 3, 9]), 10), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 9]), 1),
    (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 8, 12]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9]), 1),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9, 10, 11]), 6), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10, 13]), 2), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 10, 14]), 2),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 14]), 1), (.pos (.floor {0, 2, 3, 5} [0, 1, 3, 4, 6, 7, 11, 13]), 1),
    (.pos (.floor {0, 2, 4, 5} [0, 1, 3, 5, 6, 8, 11, 14]), 1), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 10, 12, 13, 14]), 1), (.pos (.contact 0 1), 6),
    (.pos (.contact 0 2), 1), (.pos (.pair 1 2 (none : Option (Fin 15))), 2), (.pos (.nosilent 0 7 1 4), 4),
    (.pos (.nosilent 0 8 1 5), 4), (.pos (.pair 1 6 (none : Option (Fin 15))), 2), (.pos (.nosilent 0 9 2 3), 1),
    (.pos (.sees 0 3 [4, 7, 12, 13]), 4), (.pos (.sees 0 4 [5, 8, 12, 14]), 4), (.pos (.sees 0 5 [6, 10, 11, 13, 14]), 1),
    (.pos (.sees 2 0 [1, 7, 8]), 3), (.pos (.sees 2 3 [4, 7, 12, 13]), 2), (.pos (.sees 2 4 [5, 8, 12, 14]), 2),
    (.pos (.sees 3 0 [1, 7, 8]), 1), (.pos (.sees 3 3 [4, 7, 12, 13]), 2), (.pos (.sees 3 4 [5, 8, 12, 14]), 2),
    (.pos (.sees 6 0 [1, 7, 8]), 3), (.pos (.sees 6 3 [4, 7, 12, 13]), 2), (.pos (.sees 6 4 [5, 8, 12, 14]), 2),
    (.pos (.sees 10 0 [1, 7, 8]), 2), (.pos (.sees 12 5 [6, 10, 11, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0142_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [11], [], [527], [4531], [541], [557], [3661], [9301], [17509], [10329], [18537], [10459], [18795], [29813], [], [], [], [], [], [], [], [12432], [20768], [27712], [386], [12432], [20768], [386], [12432], [20768], [386], [12432], [20768], [386], [27712]]

/-- The masks are those of the entries. -/
theorem base0_0142_leafM_ok : base0_0142_leafM = base0_0142_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0142_plainE : base0_0142.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0142_inj : Function.Injective base0_0142.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0142_ok : Leaf.okPart base0_0142 [] base0_0142_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0142_chunk0 : Leaf.unkPartM base0_0142_leaf base0_0142_leafM (List.take 32 base0_0142_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0142_chunk1 : Leaf.unkPartM base0_0142_leaf base0_0142_leafM (List.take 32 (List.drop 32 base0_0142_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0142_chunk2 : Leaf.unkPartM base0_0142_leaf base0_0142_leafM (List.take 32 (List.drop 64 base0_0142_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0142_chunk3 : Leaf.unkPartM base0_0142_leaf base0_0142_leafM (List.take 32 (List.drop 96 base0_0142_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0142_chunk4 : Leaf.unkPartM base0_0142_leaf base0_0142_leafM (List.take 32 (List.drop 128 base0_0142_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0142_rest : Leaf.restPart base0_0142 base0_0142_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0142_checked : Leaf.check base0_0142 [] base0_0142_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0142) (ok := base0_0142_leaf) (chunks := [(List.take 32 base0_0142_U), (List.take 32 (List.drop 32 base0_0142_U)), (List.take 32 (List.drop 64 base0_0142_U)), (List.take 32 (List.drop 96 base0_0142_U)), (List.take 32 (List.drop 128 base0_0142_U))]) base0_0142_ok rfl ?_ base0_0142_leafM_ok ?_ base0_0142_rest
  · rw [base0_0142_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0142_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0142_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0142_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0142_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0142_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 143. A private group that is empty is not listed. -/
def base0_0143 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {2, 3}, {2, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 2, 1, 1, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0143_nz : NeZero base0_0143.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0143_U : List (Fin base0_0143.n × Fin base0_0143.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (11 : Fin 14))]

theorem base0_0143_unknowns : base0_0143.unknownList = base0_0143_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0143_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 6), 1), (.pos (.paircap 5 6), 3),
    (.pos (.paircap 5 12), 1), (.pos (.floor {1, 2} [0, 2, 3, 9]), 1), (.pos (.floor {1, 3} [0, 2, 4, 10]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 13]), 3), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 10, 11]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 12]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 13]), 1), (.pos (.contact 0 1), 4), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 3), 1), (.pos (.pair 1 4 (some 7 : Option (Fin 14))), 1), (.pos (.nosilent 0 7 1 4), 2),
    (.pos (.nosilent 0 8 1 5), 4), (.pos (.nosilent 0 9 2 3), 2), (.pos (.sees 0 3 [4, 7, 10, 11]), 2),
    (.pos (.sees 2 0 [1, 7, 8]), 1), (.pos (.sees 2 5 [6, 12, 13]), 1), (.pos (.sees 3 0 [1, 7, 8]), 1),
    (.pos (.sees 4 4 [5, 8, 13]), 1), (.pos (.sees 6 0 [1, 7, 8]), 1), (.pos (.sees 6 1 [2, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0143_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [525], [1045], [8289], [3613], [6233], [12393], [], [], [], [], [], [], [], [3216], [386], [12352], [386], [8480], [386], [1540]]

/-- The masks are those of the entries. -/
theorem base0_0143_leafM_ok : base0_0143_leafM = base0_0143_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0143_plainE : base0_0143.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0143_inj : Function.Injective base0_0143.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0143_ok : Leaf.okPart base0_0143 [] base0_0143_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0143_chunk0 : Leaf.unkPartM base0_0143_leaf base0_0143_leafM (List.take 32 base0_0143_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0143_chunk1 : Leaf.unkPartM base0_0143_leaf base0_0143_leafM (List.take 32 (List.drop 32 base0_0143_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0143_chunk2 : Leaf.unkPartM base0_0143_leaf base0_0143_leafM (List.take 32 (List.drop 64 base0_0143_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0143_chunk3 : Leaf.unkPartM base0_0143_leaf base0_0143_leafM (List.take 32 (List.drop 96 base0_0143_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0143_chunk4 : Leaf.unkPartM base0_0143_leaf base0_0143_leafM (List.take 32 (List.drop 128 base0_0143_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0143_rest : Leaf.restPart base0_0143 base0_0143_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0143_checked : Leaf.check base0_0143 [] base0_0143_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0143) (ok := base0_0143_leaf) (chunks := [(List.take 32 base0_0143_U), (List.take 32 (List.drop 32 base0_0143_U)), (List.take 32 (List.drop 64 base0_0143_U)), (List.take 32 (List.drop 96 base0_0143_U)), (List.take 32 (List.drop 128 base0_0143_U))]) base0_0143_ok rfl ?_ base0_0143_leafM_ok ?_ base0_0143_rest
  · rw [base0_0143_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0143_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0143_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0143_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0143_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0143_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 144. A private group that is empty is not listed. -/
def base0_0144 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {2, 4}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 2, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0144_nz : NeZero base0_0144.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0144_U : List (Fin base0_0144.n × Fin base0_0144.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (14 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (10 : Fin 15))]

theorem base0_0144_unknowns : base0_0144.unknownList = base0_0144_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0144_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 8), (.pos (.cap 2), 3), (.pos (.cap 3), 3),
    (.pos (.cap 5), 3), (.pos (.paircap 2 4), 1), (.pos (.paircap 6 11), 3),
    (.pos (.floor {0, 4} [0, 1, 5, 8]), 3), (.pos (.floor {1, 2} [0, 2, 3, 9]), 3), (.pos (.floor {1, 3} [0, 2, 4, 10]), 4),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9, 11]), 3), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 12, 14]), 3), (.pos (.contact 0 1), 5),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1), (.pos (.contact 0 5), 1),
    (.pos (.contact 0 6), 1), (.pos (.pair 1 3 (none : Option (Fin 15))), 3), (.pos (.nosilent 0 7 1 4), 4),
    (.pos (.nosilent 0 8 1 5), 4), (.pos (.nosilent 0 9 2 3), 1), (.pos (.sees 0 2 [3, 9, 11, 12]), 1),
    (.pos (.sees 0 3 [4, 7, 10, 13]), 4), (.pos (.sees 0 4 [5, 8, 11, 14]), 1), (.pos (.sees 0 5 [6, 12, 13, 14]), 4),
    (.pos (.sees 2 0 [1, 7, 8]), 3), (.pos (.sees 2 5 [6, 12, 13, 14]), 3), (.pos (.sees 3 3 [4, 7, 10, 13]), 3),
    (.pos (.sees 5 3 [4, 7, 10, 13]), 3)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0144_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [291], [525], [1045], [2605], [22633], [], [], [], [], [], [], [], [], [], [6664], [9360], [18720], [28736], [386], [28736], [9360], [9360]]

/-- The masks are those of the entries. -/
theorem base0_0144_leafM_ok : base0_0144_leafM = base0_0144_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0144_plainE : base0_0144.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0144_inj : Function.Injective base0_0144.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0144_ok : Leaf.okPart base0_0144 [] base0_0144_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0144_chunk0 : Leaf.unkPartM base0_0144_leaf base0_0144_leafM (List.take 32 base0_0144_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0144_chunk1 : Leaf.unkPartM base0_0144_leaf base0_0144_leafM (List.take 32 (List.drop 32 base0_0144_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0144_chunk2 : Leaf.unkPartM base0_0144_leaf base0_0144_leafM (List.take 32 (List.drop 64 base0_0144_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0144_chunk3 : Leaf.unkPartM base0_0144_leaf base0_0144_leafM (List.take 32 (List.drop 96 base0_0144_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0144_chunk4 : Leaf.unkPartM base0_0144_leaf base0_0144_leafM (List.take 32 (List.drop 128 base0_0144_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0144_rest : Leaf.restPart base0_0144 base0_0144_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0144_checked : Leaf.check base0_0144 [] base0_0144_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0144) (ok := base0_0144_leaf) (chunks := [(List.take 32 base0_0144_U), (List.take 32 (List.drop 32 base0_0144_U)), (List.take 32 (List.drop 64 base0_0144_U)), (List.take 32 (List.drop 96 base0_0144_U)), (List.take 32 (List.drop 128 base0_0144_U))]) base0_0144_ok rfl ?_ base0_0144_leafM_ok ?_ base0_0144_rest
  · rw [base0_0144_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0144_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0144_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0144_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0144_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0144_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 145. A private group that is empty is not listed. -/
def base0_0145 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {2, 5}, {3, 4}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 2, 2, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0145_nz : NeZero base0_0145.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0145_U : List (Fin base0_0145.n × Fin base0_0145.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (10 : Fin 14))]

theorem base0_0145_unknowns : base0_0145.unknownList = base0_0145_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0145_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 4), 2), (.pos (.cap 6), 2),
    (.pos (.floor {1, 3} [0, 2, 4, 10]), 2), (.pos (.floor {2, 5} [0, 3, 6, 11]), 2), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 12, 13]), 2),
    (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 4), 2), (.pos (.nosilent 0 8 1 5), 3),
    (.pos (.nosilent 0 9 2 3), 3), (.pos (.sees 0 3 [4, 7, 10, 12]), 1), (.pos (.sees 0 5 [6, 11, 13]), 1),
    (.pos (.sees 4 0 [1, 7, 8]), 2), (.pos (.sees 4 2 [3, 9, 11]), 2), (.pos (.sees 6 0 [1, 7, 8]), 2),
    (.pos (.sees 6 1 [2, 9, 10]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0145_leafM : List (List ℕ) :=
  [[], [], [], [1045], [2121], [12401], [], [], [], [], [], [], [], [5264], [10304], [386], [2568], [386], [1540]]

/-- The masks are those of the entries. -/
theorem base0_0145_leafM_ok : base0_0145_leafM = base0_0145_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0145_plainE : base0_0145.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0145_inj : Function.Injective base0_0145.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0145_ok : Leaf.okPart base0_0145 [] base0_0145_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0145_chunk0 : Leaf.unkPartM base0_0145_leaf base0_0145_leafM (List.take 32 base0_0145_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0145_chunk1 : Leaf.unkPartM base0_0145_leaf base0_0145_leafM (List.take 32 (List.drop 32 base0_0145_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0145_chunk2 : Leaf.unkPartM base0_0145_leaf base0_0145_leafM (List.take 32 (List.drop 64 base0_0145_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0145_chunk3 : Leaf.unkPartM base0_0145_leaf base0_0145_leafM (List.take 32 (List.drop 96 base0_0145_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0145_chunk4 : Leaf.unkPartM base0_0145_leaf base0_0145_leafM (List.take 32 (List.drop 128 base0_0145_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0145_rest : Leaf.restPart base0_0145 base0_0145_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0145_checked : Leaf.check base0_0145 [] base0_0145_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0145) (ok := base0_0145_leaf) (chunks := [(List.take 32 base0_0145_U), (List.take 32 (List.drop 32 base0_0145_U)), (List.take 32 (List.drop 64 base0_0145_U)), (List.take 32 (List.drop 96 base0_0145_U)), (List.take 32 (List.drop 128 base0_0145_U))]) base0_0145_ok rfl ?_ base0_0145_leafM_ok ?_ base0_0145_rest
  · rw [base0_0145_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0145_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0145_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0145_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0145_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0145_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 146. A private group that is empty is not listed. -/
def base0_0146 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0146_nz : NeZero base0_0146.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0146_U : List (Fin base0_0146.n × Fin base0_0146.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (9 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (7 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (7 : Fin 16)), ((3 : Fin 16), (8 : Fin 16)), ((3 : Fin 16), (10 : Fin 16)), ((3 : Fin 16), (11 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (8 : Fin 16)), ((4 : Fin 16), (9 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (13 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (9 : Fin 16)), ((5 : Fin 16), (10 : Fin 16)), ((5 : Fin 16), (12 : Fin 16)), ((5 : Fin 16), (13 : Fin 16)), ((5 : Fin 16), (14 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (11 : Fin 16)), ((6 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (2 : Fin 16)), ((7 : Fin 16), (3 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (9 : Fin 16)), ((7 : Fin 16), (11 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (15 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (3 : Fin 16)), ((8 : Fin 16), (4 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (9 : Fin 16)), ((8 : Fin 16), (10 : Fin 16)), ((8 : Fin 16), (12 : Fin 16)), ((8 : Fin 16), (13 : Fin 16)), ((8 : Fin 16), (14 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (1 : Fin 16)), ((9 : Fin 16), (4 : Fin 16)), ((9 : Fin 16), (5 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (7 : Fin 16)), ((9 : Fin 16), (8 : Fin 16)), ((9 : Fin 16), (14 : Fin 16)), ((9 : Fin 16), (15 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (3 : Fin 16)), ((10 : Fin 16), (5 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (8 : Fin 16)), ((10 : Fin 16), (13 : Fin 16)), ((10 : Fin 16), (15 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (3 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (6 : Fin 16)), ((11 : Fin 16), (7 : Fin 16)), ((11 : Fin 16), (12 : Fin 16)), ((11 : Fin 16), (13 : Fin 16)), ((11 : Fin 16), (14 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (5 : Fin 16)), ((12 : Fin 16), (6 : Fin 16)), ((12 : Fin 16), (8 : Fin 16)), ((12 : Fin 16), (11 : Fin 16)), ((12 : Fin 16), (15 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (4 : Fin 16)), ((13 : Fin 16), (5 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (8 : Fin 16)), ((13 : Fin 16), (10 : Fin 16)), ((13 : Fin 16), (11 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (5 : Fin 16)), ((14 : Fin 16), (8 : Fin 16)), ((14 : Fin 16), (9 : Fin 16)), ((14 : Fin 16), (11 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (7 : Fin 16)), ((15 : Fin 16), (9 : Fin 16)), ((15 : Fin 16), (10 : Fin 16)), ((15 : Fin 16), (12 : Fin 16))]

theorem base0_0146_unknowns : base0_0146.unknownList = base0_0146_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0146_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 1), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 6), 1), (.pos (.floor {1, 2} [0, 2, 3, 9]), 1),
    (.pos (.floor {2, 5} [0, 3, 6, 13]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 10, 12]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10, 14]), 1),
    (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 11, 15]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 12, 13, 14]), 1), (.pos (.contact 0 1), 3),
    (.pos (.pair 1 3 (none : Option (Fin 16))), 1), (.pos (.pair 1 4 (some 7 : Option (Fin 16))), 1), (.pos (.nosilent 0 7 1 4), 2),
    (.pos (.nosilent 0 8 1 5), 1), (.pos (.nosilent 0 9 2 3), 1), (.pos (.sees 0 3 [4, 7, 10, 12, 14]), 1),
    (.pos (.sees 0 4 [5, 8, 11, 15]), 2), (.pos (.sees 2 0 [1, 7, 8]), 1), (.pos (.sees 3 4 [5, 8, 11, 15]), 1),
    (.pos (.sees 4 4 [5, 8, 11, 15]), 1), (.pos (.sees 6 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0146_leafM : List (List ℕ) :=
  [[], [], [], [], [], [525], [8265], [5661], [17493], [34917], [28761], [], [], [], [], [], [], [21648], [35104], [386], [35104], [35104], [386]]

/-- The masks are those of the entries. -/
theorem base0_0146_leafM_ok : base0_0146_leafM = base0_0146_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0146_plainE : base0_0146.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0146_inj : Function.Injective base0_0146.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0146_ok : Leaf.okPart base0_0146 [] base0_0146_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0146_chunk0 : Leaf.unkPartM base0_0146_leaf base0_0146_leafM (List.take 32 base0_0146_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0146_chunk1 : Leaf.unkPartM base0_0146_leaf base0_0146_leafM (List.take 32 (List.drop 32 base0_0146_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0146_chunk2 : Leaf.unkPartM base0_0146_leaf base0_0146_leafM (List.take 32 (List.drop 64 base0_0146_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0146_chunk3 : Leaf.unkPartM base0_0146_leaf base0_0146_leafM (List.take 32 (List.drop 96 base0_0146_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0146_chunk4 : Leaf.unkPartM base0_0146_leaf base0_0146_leafM (List.take 32 (List.drop 128 base0_0146_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0146_chunk5 : Leaf.unkPartM base0_0146_leaf base0_0146_leafM (List.take 32 (List.drop 160 base0_0146_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0146_rest : Leaf.restPart base0_0146 base0_0146_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0146_checked : Leaf.check base0_0146 [] base0_0146_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0146) (ok := base0_0146_leaf) (chunks := [(List.take 32 base0_0146_U), (List.take 32 (List.drop 32 base0_0146_U)), (List.take 32 (List.drop 64 base0_0146_U)), (List.take 32 (List.drop 96 base0_0146_U)), (List.take 32 (List.drop 128 base0_0146_U)), (List.take 32 (List.drop 160 base0_0146_U))]) base0_0146_ok rfl ?_ base0_0146_leafM_ok ?_ base0_0146_rest
  · rw [base0_0146_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0146_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0146_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0146_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0146_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0146_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0146_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 147. A private group that is empty is not listed. -/
def base0_0147 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0147_nz : NeZero base0_0147.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0147_U : List (Fin base0_0147.n × Fin base0_0147.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (9 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (7 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (7 : Fin 16)), ((3 : Fin 16), (8 : Fin 16)), ((3 : Fin 16), (10 : Fin 16)), ((3 : Fin 16), (11 : Fin 16)), ((3 : Fin 16), (13 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (8 : Fin 16)), ((4 : Fin 16), (9 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (12 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (9 : Fin 16)), ((5 : Fin 16), (10 : Fin 16)), ((5 : Fin 16), (12 : Fin 16)), ((5 : Fin 16), (14 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (11 : Fin 16)), ((6 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (2 : Fin 16)), ((7 : Fin 16), (3 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (9 : Fin 16)), ((7 : Fin 16), (11 : Fin 16)), ((7 : Fin 16), (12 : Fin 16)), ((7 : Fin 16), (15 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (3 : Fin 16)), ((8 : Fin 16), (4 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (9 : Fin 16)), ((8 : Fin 16), (10 : Fin 16)), ((8 : Fin 16), (12 : Fin 16)), ((8 : Fin 16), (14 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (1 : Fin 16)), ((9 : Fin 16), (4 : Fin 16)), ((9 : Fin 16), (5 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (7 : Fin 16)), ((9 : Fin 16), (8 : Fin 16)), ((9 : Fin 16), (13 : Fin 16)), ((9 : Fin 16), (14 : Fin 16)), ((9 : Fin 16), (15 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (3 : Fin 16)), ((10 : Fin 16), (5 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (8 : Fin 16)), ((10 : Fin 16), (12 : Fin 16)), ((10 : Fin 16), (15 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (3 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (6 : Fin 16)), ((11 : Fin 16), (7 : Fin 16)), ((11 : Fin 16), (12 : Fin 16)), ((11 : Fin 16), (14 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (4 : Fin 16)), ((12 : Fin 16), (5 : Fin 16)), ((12 : Fin 16), (7 : Fin 16)), ((12 : Fin 16), (8 : Fin 16)), ((12 : Fin 16), (10 : Fin 16)), ((12 : Fin 16), (11 : Fin 16)), ((12 : Fin 16), (13 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (3 : Fin 16)), ((13 : Fin 16), (6 : Fin 16)), ((13 : Fin 16), (9 : Fin 16)), ((13 : Fin 16), (12 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (5 : Fin 16)), ((14 : Fin 16), (8 : Fin 16)), ((14 : Fin 16), (9 : Fin 16)), ((14 : Fin 16), (11 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (7 : Fin 16)), ((15 : Fin 16), (9 : Fin 16)), ((15 : Fin 16), (10 : Fin 16))]

theorem base0_0147_unknowns : base0_0147.unknownList = base0_0147_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0147_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.paircap 3 6), 1),
    (.pos (.paircap 9 13), 1), (.pos (.floor {1, 2} [0, 2, 3, 9]), 1), (.pos (.floor {1, 3} [0, 2, 4, 10]), 1),
    (.pos (.floor {1, 4} [0, 2, 5, 11]), 1), (.pos (.floor {2, 5} [0, 3, 6, 12]), 1), (.pos (.contact 0 1), 2),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.nosilent 0 8 1 5), 1), (.pos (.nosilent 0 9 2 3), 1),
    (.pos (.sees 0 3 [4, 7, 10, 13, 14]), 1), (.pos (.sees 0 4 [5, 8, 11, 13, 15]), 1), (.pos (.sees 0 5 [6, 12, 14, 15]), 1),
    (.pos (.sees 2 0 [1, 7, 8]), 1), (.pos (.sees 2 5 [6, 12, 14, 15]), 1), (.pos (.sees 13 1 [2, 9, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0147_leafM : List (List ℕ) :=
  [[], [], [], [], [525], [1045], [2085], [4169], [], [], [], [], [25744], [43296], [53312], [386], [53312], [3588]]

/-- The masks are those of the entries. -/
theorem base0_0147_leafM_ok : base0_0147_leafM = base0_0147_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0147_plainE : base0_0147.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0147_inj : Function.Injective base0_0147.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0147_ok : Leaf.okPart base0_0147 [] base0_0147_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0147_chunk0 : Leaf.unkPartM base0_0147_leaf base0_0147_leafM (List.take 32 base0_0147_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0147_chunk1 : Leaf.unkPartM base0_0147_leaf base0_0147_leafM (List.take 32 (List.drop 32 base0_0147_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0147_chunk2 : Leaf.unkPartM base0_0147_leaf base0_0147_leafM (List.take 32 (List.drop 64 base0_0147_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0147_chunk3 : Leaf.unkPartM base0_0147_leaf base0_0147_leafM (List.take 32 (List.drop 96 base0_0147_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0147_chunk4 : Leaf.unkPartM base0_0147_leaf base0_0147_leafM (List.take 32 (List.drop 128 base0_0147_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0147_chunk5 : Leaf.unkPartM base0_0147_leaf base0_0147_leafM (List.take 32 (List.drop 160 base0_0147_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0147_rest : Leaf.restPart base0_0147 base0_0147_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0147_checked : Leaf.check base0_0147 [] base0_0147_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0147) (ok := base0_0147_leaf) (chunks := [(List.take 32 base0_0147_U), (List.take 32 (List.drop 32 base0_0147_U)), (List.take 32 (List.drop 64 base0_0147_U)), (List.take 32 (List.drop 96 base0_0147_U)), (List.take 32 (List.drop 128 base0_0147_U)), (List.take 32 (List.drop 160 base0_0147_U))]) base0_0147_ok rfl ?_ base0_0147_leafM_ok ?_ base0_0147_rest
  · rw [base0_0147_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0147_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0147_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0147_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0147_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0147_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0147_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 148. A private group that is empty is not listed. -/
def base0_0148 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 5}, {2, 3}, {2, 5}, {3, 4}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0148_nz : NeZero base0_0148.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0148_U : List (Fin base0_0148.n × Fin base0_0148.n) :=
  [((0 : Fin 16), (0 : Fin 16)), ((0 : Fin 16), (1 : Fin 16)), ((0 : Fin 16), (2 : Fin 16)), ((0 : Fin 16), (3 : Fin 16)), ((0 : Fin 16), (4 : Fin 16)), ((0 : Fin 16), (5 : Fin 16)), ((0 : Fin 16), (6 : Fin 16)), ((0 : Fin 16), (7 : Fin 16)), ((0 : Fin 16), (8 : Fin 16)), ((0 : Fin 16), (9 : Fin 16)), ((0 : Fin 16), (10 : Fin 16)), ((0 : Fin 16), (11 : Fin 16)), ((0 : Fin 16), (12 : Fin 16)), ((0 : Fin 16), (13 : Fin 16)), ((0 : Fin 16), (14 : Fin 16)), ((0 : Fin 16), (15 : Fin 16)), ((1 : Fin 16), (0 : Fin 16)), ((1 : Fin 16), (2 : Fin 16)), ((1 : Fin 16), (3 : Fin 16)), ((1 : Fin 16), (4 : Fin 16)), ((1 : Fin 16), (5 : Fin 16)), ((1 : Fin 16), (6 : Fin 16)), ((1 : Fin 16), (9 : Fin 16)), ((1 : Fin 16), (10 : Fin 16)), ((1 : Fin 16), (11 : Fin 16)), ((1 : Fin 16), (12 : Fin 16)), ((1 : Fin 16), (13 : Fin 16)), ((1 : Fin 16), (14 : Fin 16)), ((1 : Fin 16), (15 : Fin 16)), ((2 : Fin 16), (0 : Fin 16)), ((2 : Fin 16), (1 : Fin 16)), ((2 : Fin 16), (3 : Fin 16)), ((2 : Fin 16), (4 : Fin 16)), ((2 : Fin 16), (5 : Fin 16)), ((2 : Fin 16), (6 : Fin 16)), ((2 : Fin 16), (7 : Fin 16)), ((2 : Fin 16), (8 : Fin 16)), ((2 : Fin 16), (12 : Fin 16)), ((2 : Fin 16), (13 : Fin 16)), ((2 : Fin 16), (14 : Fin 16)), ((2 : Fin 16), (15 : Fin 16)), ((3 : Fin 16), (0 : Fin 16)), ((3 : Fin 16), (1 : Fin 16)), ((3 : Fin 16), (2 : Fin 16)), ((3 : Fin 16), (4 : Fin 16)), ((3 : Fin 16), (5 : Fin 16)), ((3 : Fin 16), (6 : Fin 16)), ((3 : Fin 16), (7 : Fin 16)), ((3 : Fin 16), (8 : Fin 16)), ((3 : Fin 16), (10 : Fin 16)), ((3 : Fin 16), (11 : Fin 16)), ((3 : Fin 16), (14 : Fin 16)), ((3 : Fin 16), (15 : Fin 16)), ((4 : Fin 16), (0 : Fin 16)), ((4 : Fin 16), (1 : Fin 16)), ((4 : Fin 16), (2 : Fin 16)), ((4 : Fin 16), (3 : Fin 16)), ((4 : Fin 16), (5 : Fin 16)), ((4 : Fin 16), (6 : Fin 16)), ((4 : Fin 16), (8 : Fin 16)), ((4 : Fin 16), (9 : Fin 16)), ((4 : Fin 16), (11 : Fin 16)), ((4 : Fin 16), (13 : Fin 16)), ((4 : Fin 16), (15 : Fin 16)), ((5 : Fin 16), (0 : Fin 16)), ((5 : Fin 16), (1 : Fin 16)), ((5 : Fin 16), (2 : Fin 16)), ((5 : Fin 16), (3 : Fin 16)), ((5 : Fin 16), (4 : Fin 16)), ((5 : Fin 16), (6 : Fin 16)), ((5 : Fin 16), (7 : Fin 16)), ((5 : Fin 16), (9 : Fin 16)), ((5 : Fin 16), (10 : Fin 16)), ((5 : Fin 16), (11 : Fin 16)), ((5 : Fin 16), (12 : Fin 16)), ((5 : Fin 16), (13 : Fin 16)), ((6 : Fin 16), (0 : Fin 16)), ((6 : Fin 16), (1 : Fin 16)), ((6 : Fin 16), (2 : Fin 16)), ((6 : Fin 16), (3 : Fin 16)), ((6 : Fin 16), (4 : Fin 16)), ((6 : Fin 16), (5 : Fin 16)), ((6 : Fin 16), (7 : Fin 16)), ((6 : Fin 16), (8 : Fin 16)), ((6 : Fin 16), (9 : Fin 16)), ((6 : Fin 16), (10 : Fin 16)), ((6 : Fin 16), (12 : Fin 16)), ((6 : Fin 16), (14 : Fin 16)), ((7 : Fin 16), (0 : Fin 16)), ((7 : Fin 16), (2 : Fin 16)), ((7 : Fin 16), (3 : Fin 16)), ((7 : Fin 16), (5 : Fin 16)), ((7 : Fin 16), (6 : Fin 16)), ((7 : Fin 16), (9 : Fin 16)), ((7 : Fin 16), (11 : Fin 16)), ((7 : Fin 16), (13 : Fin 16)), ((7 : Fin 16), (15 : Fin 16)), ((8 : Fin 16), (0 : Fin 16)), ((8 : Fin 16), (2 : Fin 16)), ((8 : Fin 16), (3 : Fin 16)), ((8 : Fin 16), (4 : Fin 16)), ((8 : Fin 16), (6 : Fin 16)), ((8 : Fin 16), (9 : Fin 16)), ((8 : Fin 16), (10 : Fin 16)), ((8 : Fin 16), (11 : Fin 16)), ((8 : Fin 16), (12 : Fin 16)), ((8 : Fin 16), (13 : Fin 16)), ((9 : Fin 16), (0 : Fin 16)), ((9 : Fin 16), (1 : Fin 16)), ((9 : Fin 16), (4 : Fin 16)), ((9 : Fin 16), (5 : Fin 16)), ((9 : Fin 16), (6 : Fin 16)), ((9 : Fin 16), (7 : Fin 16)), ((9 : Fin 16), (8 : Fin 16)), ((9 : Fin 16), (14 : Fin 16)), ((9 : Fin 16), (15 : Fin 16)), ((10 : Fin 16), (0 : Fin 16)), ((10 : Fin 16), (1 : Fin 16)), ((10 : Fin 16), (3 : Fin 16)), ((10 : Fin 16), (5 : Fin 16)), ((10 : Fin 16), (6 : Fin 16)), ((10 : Fin 16), (8 : Fin 16)), ((10 : Fin 16), (13 : Fin 16)), ((10 : Fin 16), (15 : Fin 16)), ((11 : Fin 16), (0 : Fin 16)), ((11 : Fin 16), (1 : Fin 16)), ((11 : Fin 16), (3 : Fin 16)), ((11 : Fin 16), (4 : Fin 16)), ((11 : Fin 16), (5 : Fin 16)), ((11 : Fin 16), (7 : Fin 16)), ((11 : Fin 16), (8 : Fin 16)), ((11 : Fin 16), (12 : Fin 16)), ((11 : Fin 16), (14 : Fin 16)), ((12 : Fin 16), (0 : Fin 16)), ((12 : Fin 16), (1 : Fin 16)), ((12 : Fin 16), (2 : Fin 16)), ((12 : Fin 16), (5 : Fin 16)), ((12 : Fin 16), (6 : Fin 16)), ((12 : Fin 16), (8 : Fin 16)), ((12 : Fin 16), (11 : Fin 16)), ((12 : Fin 16), (15 : Fin 16)), ((13 : Fin 16), (0 : Fin 16)), ((13 : Fin 16), (1 : Fin 16)), ((13 : Fin 16), (2 : Fin 16)), ((13 : Fin 16), (4 : Fin 16)), ((13 : Fin 16), (5 : Fin 16)), ((13 : Fin 16), (7 : Fin 16)), ((13 : Fin 16), (8 : Fin 16)), ((13 : Fin 16), (10 : Fin 16)), ((13 : Fin 16), (14 : Fin 16)), ((14 : Fin 16), (0 : Fin 16)), ((14 : Fin 16), (1 : Fin 16)), ((14 : Fin 16), (2 : Fin 16)), ((14 : Fin 16), (3 : Fin 16)), ((14 : Fin 16), (6 : Fin 16)), ((14 : Fin 16), (9 : Fin 16)), ((14 : Fin 16), (11 : Fin 16)), ((14 : Fin 16), (13 : Fin 16)), ((15 : Fin 16), (0 : Fin 16)), ((15 : Fin 16), (1 : Fin 16)), ((15 : Fin 16), (2 : Fin 16)), ((15 : Fin 16), (3 : Fin 16)), ((15 : Fin 16), (4 : Fin 16)), ((15 : Fin 16), (7 : Fin 16)), ((15 : Fin 16), (9 : Fin 16)), ((15 : Fin 16), (10 : Fin 16)), ((15 : Fin 16), (12 : Fin 16))]

theorem base0_0148_unknowns : base0_0148.unknownList = base0_0148_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0148_leaf : List (Row 16 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.floor {1} [0, 2]), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 8 1 5), 1),
    (.pos (.nosilent 0 9 2 3), 1), (.pos (.sees 0 3 [4, 7, 10, 12, 14]), 1), (.pos (.sees 0 5 [6, 11, 13, 15]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0148_leafM : List (List ℕ) :=
  [[], [5], [9], [], [], [], [], [21648], [43072]]

/-- The masks are those of the entries. -/
theorem base0_0148_leafM_ok : base0_0148_leafM = base0_0148_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0148_plainE : base0_0148.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0148_inj : Function.Injective base0_0148.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0148_ok : Leaf.okPart base0_0148 [] base0_0148_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0148_chunk0 : Leaf.unkPartM base0_0148_leaf base0_0148_leafM (List.take 32 base0_0148_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0148_chunk1 : Leaf.unkPartM base0_0148_leaf base0_0148_leafM (List.take 32 (List.drop 32 base0_0148_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0148_chunk2 : Leaf.unkPartM base0_0148_leaf base0_0148_leafM (List.take 32 (List.drop 64 base0_0148_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0148_chunk3 : Leaf.unkPartM base0_0148_leaf base0_0148_leafM (List.take 32 (List.drop 96 base0_0148_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0148_chunk4 : Leaf.unkPartM base0_0148_leaf base0_0148_leafM (List.take 32 (List.drop 128 base0_0148_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0148_chunk5 : Leaf.unkPartM base0_0148_leaf base0_0148_leafM (List.take 32 (List.drop 160 base0_0148_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0148_rest : Leaf.restPart base0_0148 base0_0148_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0148_checked : Leaf.check base0_0148 [] base0_0148_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0148) (ok := base0_0148_leaf) (chunks := [(List.take 32 base0_0148_U), (List.take 32 (List.drop 32 base0_0148_U)), (List.take 32 (List.drop 64 base0_0148_U)), (List.take 32 (List.drop 96 base0_0148_U)), (List.take 32 (List.drop 128 base0_0148_U)), (List.take 32 (List.drop 160 base0_0148_U))]) base0_0148_ok rfl ?_ base0_0148_leafM_ok ?_ base0_0148_rest
  · rw [base0_0148_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0148_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0148_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0148_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0148_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0148_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0148_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 149. A private group that is empty is not listed. -/
def base0_0149 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 5}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0149_nz : NeZero base0_0149.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0149_U : List (Fin base0_0149.n × Fin base0_0149.n) :=
  [((0 : Fin 17), (0 : Fin 17)), ((0 : Fin 17), (1 : Fin 17)), ((0 : Fin 17), (2 : Fin 17)), ((0 : Fin 17), (3 : Fin 17)), ((0 : Fin 17), (4 : Fin 17)), ((0 : Fin 17), (5 : Fin 17)), ((0 : Fin 17), (6 : Fin 17)), ((0 : Fin 17), (7 : Fin 17)), ((0 : Fin 17), (8 : Fin 17)), ((0 : Fin 17), (9 : Fin 17)), ((0 : Fin 17), (10 : Fin 17)), ((0 : Fin 17), (11 : Fin 17)), ((0 : Fin 17), (12 : Fin 17)), ((0 : Fin 17), (13 : Fin 17)), ((0 : Fin 17), (14 : Fin 17)), ((0 : Fin 17), (15 : Fin 17)), ((0 : Fin 17), (16 : Fin 17)), ((1 : Fin 17), (0 : Fin 17)), ((1 : Fin 17), (2 : Fin 17)), ((1 : Fin 17), (3 : Fin 17)), ((1 : Fin 17), (4 : Fin 17)), ((1 : Fin 17), (5 : Fin 17)), ((1 : Fin 17), (6 : Fin 17)), ((1 : Fin 17), (9 : Fin 17)), ((1 : Fin 17), (10 : Fin 17)), ((1 : Fin 17), (11 : Fin 17)), ((1 : Fin 17), (12 : Fin 17)), ((1 : Fin 17), (13 : Fin 17)), ((1 : Fin 17), (14 : Fin 17)), ((1 : Fin 17), (15 : Fin 17)), ((1 : Fin 17), (16 : Fin 17)), ((2 : Fin 17), (0 : Fin 17)), ((2 : Fin 17), (1 : Fin 17)), ((2 : Fin 17), (3 : Fin 17)), ((2 : Fin 17), (4 : Fin 17)), ((2 : Fin 17), (5 : Fin 17)), ((2 : Fin 17), (6 : Fin 17)), ((2 : Fin 17), (7 : Fin 17)), ((2 : Fin 17), (8 : Fin 17)), ((2 : Fin 17), (12 : Fin 17)), ((2 : Fin 17), (13 : Fin 17)), ((2 : Fin 17), (14 : Fin 17)), ((2 : Fin 17), (15 : Fin 17)), ((2 : Fin 17), (16 : Fin 17)), ((3 : Fin 17), (0 : Fin 17)), ((3 : Fin 17), (1 : Fin 17)), ((3 : Fin 17), (2 : Fin 17)), ((3 : Fin 17), (4 : Fin 17)), ((3 : Fin 17), (5 : Fin 17)), ((3 : Fin 17), (6 : Fin 17)), ((3 : Fin 17), (7 : Fin 17)), ((3 : Fin 17), (8 : Fin 17)), ((3 : Fin 17), (10 : Fin 17)), ((3 : Fin 17), (11 : Fin 17)), ((3 : Fin 17), (14 : Fin 17)), ((3 : Fin 17), (15 : Fin 17)), ((3 : Fin 17), (16 : Fin 17)), ((4 : Fin 17), (0 : Fin 17)), ((4 : Fin 17), (1 : Fin 17)), ((4 : Fin 17), (2 : Fin 17)), ((4 : Fin 17), (3 : Fin 17)), ((4 : Fin 17), (5 : Fin 17)), ((4 : Fin 17), (6 : Fin 17)), ((4 : Fin 17), (8 : Fin 17)), ((4 : Fin 17), (9 : Fin 17)), ((4 : Fin 17), (11 : Fin 17)), ((4 : Fin 17), (12 : Fin 17)), ((4 : Fin 17), (13 : Fin 17)), ((4 : Fin 17), (16 : Fin 17)), ((5 : Fin 17), (0 : Fin 17)), ((5 : Fin 17), (1 : Fin 17)), ((5 : Fin 17), (2 : Fin 17)), ((5 : Fin 17), (3 : Fin 17)), ((5 : Fin 17), (4 : Fin 17)), ((5 : Fin 17), (6 : Fin 17)), ((5 : Fin 17), (7 : Fin 17)), ((5 : Fin 17), (9 : Fin 17)), ((5 : Fin 17), (10 : Fin 17)), ((5 : Fin 17), (11 : Fin 17)), ((5 : Fin 17), (13 : Fin 17)), ((5 : Fin 17), (15 : Fin 17)), ((6 : Fin 17), (0 : Fin 17)), ((6 : Fin 17), (1 : Fin 17)), ((6 : Fin 17), (2 : Fin 17)), ((6 : Fin 17), (3 : Fin 17)), ((6 : Fin 17), (4 : Fin 17)), ((6 : Fin 17), (5 : Fin 17)), ((6 : Fin 17), (7 : Fin 17)), ((6 : Fin 17), (8 : Fin 17)), ((6 : Fin 17), (9 : Fin 17)), ((6 : Fin 17), (10 : Fin 17)), ((6 : Fin 17), (12 : Fin 17)), ((6 : Fin 17), (14 : Fin 17)), ((7 : Fin 17), (0 : Fin 17)), ((7 : Fin 17), (2 : Fin 17)), ((7 : Fin 17), (3 : Fin 17)), ((7 : Fin 17), (5 : Fin 17)), ((7 : Fin 17), (6 : Fin 17)), ((7 : Fin 17), (9 : Fin 17)), ((7 : Fin 17), (11 : Fin 17)), ((7 : Fin 17), (12 : Fin 17)), ((7 : Fin 17), (13 : Fin 17)), ((7 : Fin 17), (16 : Fin 17)), ((8 : Fin 17), (0 : Fin 17)), ((8 : Fin 17), (2 : Fin 17)), ((8 : Fin 17), (3 : Fin 17)), ((8 : Fin 17), (4 : Fin 17)), ((8 : Fin 17), (6 : Fin 17)), ((8 : Fin 17), (9 : Fin 17)), ((8 : Fin 17), (10 : Fin 17)), ((8 : Fin 17), (11 : Fin 17)), ((8 : Fin 17), (13 : Fin 17)), ((8 : Fin 17), (15 : Fin 17)), ((9 : Fin 17), (0 : Fin 17)), ((9 : Fin 17), (1 : Fin 17)), ((9 : Fin 17), (4 : Fin 17)), ((9 : Fin 17), (5 : Fin 17)), ((9 : Fin 17), (6 : Fin 17)), ((9 : Fin 17), (7 : Fin 17)), ((9 : Fin 17), (8 : Fin 17)), ((9 : Fin 17), (14 : Fin 17)), ((9 : Fin 17), (15 : Fin 17)), ((9 : Fin 17), (16 : Fin 17)), ((10 : Fin 17), (0 : Fin 17)), ((10 : Fin 17), (1 : Fin 17)), ((10 : Fin 17), (3 : Fin 17)), ((10 : Fin 17), (5 : Fin 17)), ((10 : Fin 17), (6 : Fin 17)), ((10 : Fin 17), (8 : Fin 17)), ((10 : Fin 17), (12 : Fin 17)), ((10 : Fin 17), (13 : Fin 17)), ((10 : Fin 17), (16 : Fin 17)), ((11 : Fin 17), (0 : Fin 17)), ((11 : Fin 17), (1 : Fin 17)), ((11 : Fin 17), (3 : Fin 17)), ((11 : Fin 17), (4 : Fin 17)), ((11 : Fin 17), (5 : Fin 17)), ((11 : Fin 17), (7 : Fin 17)), ((11 : Fin 17), (8 : Fin 17)), ((11 : Fin 17), (12 : Fin 17)), ((11 : Fin 17), (14 : Fin 17)), ((12 : Fin 17), (0 : Fin 17)), ((12 : Fin 17), (1 : Fin 17)), ((12 : Fin 17), (2 : Fin 17)), ((12 : Fin 17), (4 : Fin 17)), ((12 : Fin 17), (6 : Fin 17)), ((12 : Fin 17), (7 : Fin 17)), ((12 : Fin 17), (10 : Fin 17)), ((12 : Fin 17), (11 : Fin 17)), ((12 : Fin 17), (15 : Fin 17)), ((13 : Fin 17), (0 : Fin 17)), ((13 : Fin 17), (1 : Fin 17)), ((13 : Fin 17), (2 : Fin 17)), ((13 : Fin 17), (4 : Fin 17)), ((13 : Fin 17), (5 : Fin 17)), ((13 : Fin 17), (7 : Fin 17)), ((13 : Fin 17), (8 : Fin 17)), ((13 : Fin 17), (10 : Fin 17)), ((13 : Fin 17), (14 : Fin 17)), ((14 : Fin 17), (0 : Fin 17)), ((14 : Fin 17), (1 : Fin 17)), ((14 : Fin 17), (2 : Fin 17)), ((14 : Fin 17), (3 : Fin 17)), ((14 : Fin 17), (6 : Fin 17)), ((14 : Fin 17), (9 : Fin 17)), ((14 : Fin 17), (11 : Fin 17)), ((14 : Fin 17), (13 : Fin 17)), ((15 : Fin 17), (0 : Fin 17)), ((15 : Fin 17), (1 : Fin 17)), ((15 : Fin 17), (2 : Fin 17)), ((15 : Fin 17), (3 : Fin 17)), ((15 : Fin 17), (5 : Fin 17)), ((15 : Fin 17), (8 : Fin 17)), ((15 : Fin 17), (9 : Fin 17)), ((15 : Fin 17), (12 : Fin 17)), ((16 : Fin 17), (0 : Fin 17)), ((16 : Fin 17), (1 : Fin 17)), ((16 : Fin 17), (2 : Fin 17)), ((16 : Fin 17), (3 : Fin 17)), ((16 : Fin 17), (4 : Fin 17)), ((16 : Fin 17), (7 : Fin 17)), ((16 : Fin 17), (9 : Fin 17)), ((16 : Fin 17), (10 : Fin 17))]

theorem base0_0149_unknowns : base0_0149.unknownList = base0_0149_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0149_leaf : List (Row 17 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.cap 6), 1), (.pos (.floor {1, 2} [0, 2, 3, 9]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 10]), 1),
    (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8, 12]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 8, 14]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9, 11, 13]), 1),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10, 11, 15]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 13, 16]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 14, 15, 16]), 1),
    (.pos (.contact 0 1), 2), (.pos (.pair 1 2 (none : Option (Fin 17))), 1), (.pos (.pair 1 3 (none : Option (Fin 17))), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.nosilent 0 8 1 5), 1), (.pos (.sees 0 1 [2, 9, 10, 11]), 1),
    (.pos (.sees 0 2 [3, 9, 12, 13]), 1), (.pos (.sees 0 3 [4, 7, 10, 14, 15]), 1), (.pos (.sees 0 4 [5, 8, 12, 14, 16]), 1),
    (.pos (.sees 0 5 [6, 11, 13, 15, 16]), 1), (.pos (.sees 1 5 [6, 11, 13, 15, 16]), 1), (.pos (.sees 2 4 [5, 8, 12, 14, 16]), 1),
    (.pos (.sees 3 3 [4, 7, 10, 14, 15]), 1), (.pos (.sees 4 2 [3, 9, 12, 13]), 1), (.pos (.sees 5 1 [2, 9, 10, 11]), 1),
    (.pos (.sees 6 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0149_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [525], [1175], [4395], [16819], [10829], [35925], [77929], [114801], [], [], [], [], [], [3588], [12808], [50320], [86304], [108608], [108608], [86304], [50320], [12808], [3588], [386]]

/-- The masks are those of the entries. -/
theorem base0_0149_leafM_ok : base0_0149_leafM = base0_0149_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0149_plainE : base0_0149.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0149_inj : Function.Injective base0_0149.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0149_ok : Leaf.okPart base0_0149 [] base0_0149_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0149_chunk0 : Leaf.unkPartM base0_0149_leaf base0_0149_leafM (List.take 32 base0_0149_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0149_chunk1 : Leaf.unkPartM base0_0149_leaf base0_0149_leafM (List.take 32 (List.drop 32 base0_0149_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0149_chunk2 : Leaf.unkPartM base0_0149_leaf base0_0149_leafM (List.take 32 (List.drop 64 base0_0149_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0149_chunk3 : Leaf.unkPartM base0_0149_leaf base0_0149_leafM (List.take 32 (List.drop 96 base0_0149_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0149_chunk4 : Leaf.unkPartM base0_0149_leaf base0_0149_leafM (List.take 32 (List.drop 128 base0_0149_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0149_chunk5 : Leaf.unkPartM base0_0149_leaf base0_0149_leafM (List.take 32 (List.drop 160 base0_0149_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0149_rest : Leaf.restPart base0_0149 base0_0149_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0149_checked : Leaf.check base0_0149 [] base0_0149_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0149) (ok := base0_0149_leaf) (chunks := [(List.take 32 base0_0149_U), (List.take 32 (List.drop 32 base0_0149_U)), (List.take 32 (List.drop 64 base0_0149_U)), (List.take 32 (List.drop 96 base0_0149_U)), (List.take 32 (List.drop 128 base0_0149_U)), (List.take 32 (List.drop 160 base0_0149_U))]) base0_0149_ok rfl ?_ base0_0149_leafM_ok ?_ base0_0149_rest
  · rw [base0_0149_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0149_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0149_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0149_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0149_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0149_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0149_chunk5

/-- The labels, the sizes of their classes and the ordered edge total of
representative 150. A private group that is empty is not listed. -/
def base0_0150 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 5}, {2, 5}, {3, 4}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0150_nz : NeZero base0_0150.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0150_U : List (Fin base0_0150.n × Fin base0_0150.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (9 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (7 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (14 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (10 : Fin 15))]

theorem base0_0150_unknowns : base0_0150.unknownList = base0_0150_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0150_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 6), (.pos (.cap 1), 1), (.pos (.cap 2), 2),
    (.pos (.cap 3), 2), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.cap 6), 2), (.pos (.floor {0, 4} [0, 1, 5, 8]), 1), (.pos (.floor {1, 2} [0, 2, 3, 9]), 2),
    (.pos (.floor {2, 5} [0, 3, 6, 12]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 10]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 8, 13]), 1),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9, 11, 12]), 2), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10, 13]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10, 11]), 1),
    (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 11, 14]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 14]), 1), (.pos (.contact 0 1), 4),
    (.pos (.contact 0 3), 2), (.pos (.contact 0 5), 1), (.pos (.pair 1 2 (none : Option (Fin 15))), 1),
    (.pos (.pair 1 3 (none : Option (Fin 15))), 2), (.pos (.nosilent 0 7 1 4), 1), (.pos (.nosilent 0 8 1 5), 3),
    (.pos (.pair 1 6 (none : Option (Fin 15))), 1), (.pos (.nosilent 0 9 2 3), 2), (.pos (.pair 3 5 (none : Option (Fin 15))), 1),
    (.pos (.sees 0 3 [4, 7, 10, 13]), 3), (.pos (.sees 0 4 [5, 8, 13, 14]), 1), (.pos (.sees 0 5 [6, 11, 12, 14]), 2),
    (.pos (.sees 1 5 [6, 11, 12, 14]), 1), (.pos (.sees 2 0 [1, 7, 8]), 1), (.pos (.sees 2 4 [5, 8, 13, 14]), 1),
    (.pos (.sees 3 0 [1, 7, 8]), 1), (.pos (.sees 3 3 [4, 7, 10, 13]), 1), (.pos (.sees 3 4 [5, 8, 13, 14]), 1),
    (.pos (.sees 4 2 [3, 9, 12]), 1), (.pos (.sees 6 0 [1, 7, 8]), 1), (.pos (.sees 6 3 [4, 7, 10, 13]), 1),
    (.pos (.sees 6 4 [5, 8, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0150_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [291], [525], [4169], [1175], [8627], [6733], [9269], [3157], [18533], [20585], [], [], [], [], [], [], [], [], [], [], [9360], [24864], [22592], [22592], [386], [24864], [386], [9360], [24864], [4616], [386], [9360], [24864]]

/-- The masks are those of the entries. -/
theorem base0_0150_leafM_ok : base0_0150_leafM = base0_0150_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0150_plainE : base0_0150.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0150_inj : Function.Injective base0_0150.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0150_ok : Leaf.okPart base0_0150 [] base0_0150_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0150_chunk0 : Leaf.unkPartM base0_0150_leaf base0_0150_leafM (List.take 32 base0_0150_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0150_chunk1 : Leaf.unkPartM base0_0150_leaf base0_0150_leafM (List.take 32 (List.drop 32 base0_0150_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0150_chunk2 : Leaf.unkPartM base0_0150_leaf base0_0150_leafM (List.take 32 (List.drop 64 base0_0150_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0150_chunk3 : Leaf.unkPartM base0_0150_leaf base0_0150_leafM (List.take 32 (List.drop 96 base0_0150_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0150_chunk4 : Leaf.unkPartM base0_0150_leaf base0_0150_leafM (List.take 32 (List.drop 128 base0_0150_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0150_rest : Leaf.restPart base0_0150 base0_0150_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0150_checked : Leaf.check base0_0150 [] base0_0150_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0150) (ok := base0_0150_leaf) (chunks := [(List.take 32 base0_0150_U), (List.take 32 (List.drop 32 base0_0150_U)), (List.take 32 (List.drop 64 base0_0150_U)), (List.take 32 (List.drop 96 base0_0150_U)), (List.take 32 (List.drop 128 base0_0150_U))]) base0_0150_ok rfl ?_ base0_0150_leafM_ok ?_ base0_0150_rest
  · rw [base0_0150_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0150_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0150_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0150_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0150_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0150_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 151. A private group that is empty is not listed. -/
def base0_0151 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 2}, {1, 5}, {2, 5}, {3, 4}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 2, 2, 3], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0151_nz : NeZero base0_0151.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0151_U : List (Fin base0_0151.n × Fin base0_0151.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (12 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base0_0151_unknowns : base0_0151.unknownList = base0_0151_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0151_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 6), 2), (.pos (.paircap 4 5), 4),
    (.pos (.floor {1, 5} [0, 2, 6, 10]), 2), (.pos (.floor {2, 5} [0, 3, 6, 11]), 2), (.pos (.floor {3, 4} [0, 4, 5, 12]), 4),
    (.pos (.impossibleFloor {0, 3, 4} [0, 1, 4, 5, 7, 8, 12]), 4), (.pos (.impossibleFloor {1, 2, 5} [0, 2, 3, 6, 9, 10, 11]), 4), (.pos (.contact 0 1), 4),
    (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 2), (.pos (.nosilent 0 7 1 4), 4),
    (.pos (.nosilent 0 8 1 5), 4), (.pos (.pair 1 6 (none : Option (Fin 13))), 1), (.pos (.nosilent 0 9 2 3), 4),
    (.pos (.sees 0 5 [6, 10, 11]), 2), (.pos (.sees 6 0 [1, 7, 8]), 1), (.pos (.sees 6 3 [4, 7, 12]), 1),
    (.pos (.sees 6 4 [5, 8, 12]), 1), (.pos (.sees 9 5 [6, 10, 11]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0151_leafM : List (List ℕ) :=
  [[], [], [], [1093], [2121], [4145], [], [], [], [], [], [], [], [], [], [3136], [386], [4240], [4384], [3136]]

/-- The masks are those of the entries. -/
theorem base0_0151_leafM_ok : base0_0151_leafM = base0_0151_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0151_plainE : base0_0151.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0151_inj : Function.Injective base0_0151.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0151_ok : Leaf.okPart base0_0151 [] base0_0151_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0151_chunk0 : Leaf.unkPartM base0_0151_leaf base0_0151_leafM (List.take 32 base0_0151_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0151_chunk1 : Leaf.unkPartM base0_0151_leaf base0_0151_leafM (List.take 32 (List.drop 32 base0_0151_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0151_chunk2 : Leaf.unkPartM base0_0151_leaf base0_0151_leafM (List.take 32 (List.drop 64 base0_0151_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0151_chunk3 : Leaf.unkPartM base0_0151_leaf base0_0151_leafM (List.take 32 (List.drop 96 base0_0151_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0151_rest : Leaf.restPart base0_0151 base0_0151_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0151_checked : Leaf.check base0_0151 [] base0_0151_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0151) (ok := base0_0151_leaf) (chunks := [(List.take 32 base0_0151_U), (List.take 32 (List.drop 32 base0_0151_U)), (List.take 32 (List.drop 64 base0_0151_U)), (List.take 32 (List.drop 96 base0_0151_U))]) base0_0151_ok rfl ?_ base0_0151_leafM_ok ?_ base0_0151_rest
  · rw [base0_0151_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0151_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0151_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0151_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0151_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 152. A private group that is empty is not listed. -/
def base0_0152 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 3}, {2, 4}, {2, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 3, 1, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0152_nz : NeZero base0_0152.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0152_U : List (Fin base0_0152.n × Fin base0_0152.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (7 : Fin 13)), ((12 : Fin 13), (9 : Fin 13))]

theorem base0_0152_unknowns : base0_0152.unknownList = base0_0152_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0152_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.cap 6), 1),
    (.pos (.paircap 2 4), 2), (.pos (.paircap 5 11), 1), (.pos (.impossibleFloor {1, 3} [0, 2, 4, 9]), 2),
    (.pos (.floor {2, 5} [0, 3, 6, 11]), 1), (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7, 9]), 2), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9]), 1),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 10, 11, 12]), 1), (.pos (.contact 0 1), 2),
    (.pos (.nosilent 0 7 1 4), 2), (.pos (.nosilent 0 8 1 5), 1), (.pos (.sees 0 4 [5, 8, 10, 12]), 1),
    (.pos (.sees 3 0 [1, 7, 8]), 1), (.pos (.sees 6 0 [1, 7, 8]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0152_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [2121], [], [541], [597], [7273], [], [], [], [5408], [386], [386]]

/-- The masks are those of the entries. -/
theorem base0_0152_leafM_ok : base0_0152_leafM = base0_0152_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0152_plainE : base0_0152.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0152_inj : Function.Injective base0_0152.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0152_ok : Leaf.okPart base0_0152 [] base0_0152_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0152_chunk0 : Leaf.unkPartM base0_0152_leaf base0_0152_leafM (List.take 32 base0_0152_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0152_chunk1 : Leaf.unkPartM base0_0152_leaf base0_0152_leafM (List.take 32 (List.drop 32 base0_0152_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0152_chunk2 : Leaf.unkPartM base0_0152_leaf base0_0152_leafM (List.take 32 (List.drop 64 base0_0152_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0152_chunk3 : Leaf.unkPartM base0_0152_leaf base0_0152_leafM (List.take 32 (List.drop 96 base0_0152_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0152_rest : Leaf.restPart base0_0152 base0_0152_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0152_checked : Leaf.check base0_0152 [] base0_0152_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0152) (ok := base0_0152_leaf) (chunks := [(List.take 32 base0_0152_U), (List.take 32 (List.drop 32 base0_0152_U)), (List.take 32 (List.drop 64 base0_0152_U)), (List.take 32 (List.drop 96 base0_0152_U))]) base0_0152_ok rfl ?_ base0_0152_leafM_ok ?_ base0_0152_rest
  · rw [base0_0152_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0152_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0152_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0152_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0152_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 153. A private group that is empty is not listed. -/
def base0_0153 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 3}, {1, 4}, {2, 3}, {2, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 2, 1, 1, 2, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0153_nz : NeZero base0_0153.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0153_U : List (Fin base0_0153.n × Fin base0_0153.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (11 : Fin 14))]

theorem base0_0153_unknowns : base0_0153.unknownList = base0_0153_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0153_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 3 6), 1), (.pos (.floor {1} [0, 2]), 1),
    (.pos (.floor {2, 5} [0, 3, 6, 12]), 1), (.pos (.contact 0 1), 1), (.pos (.sees 0 3 [4, 7, 9, 11]), 1),
    (.pos (.sees 0 4 [5, 8, 10, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0153_leafM : List (List ℕ) :=
  [[], [], [5], [4169], [], [2704], [9504]]

/-- The masks are those of the entries. -/
theorem base0_0153_leafM_ok : base0_0153_leafM = base0_0153_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0153_plainE : base0_0153.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0153_inj : Function.Injective base0_0153.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0153_ok : Leaf.okPart base0_0153 [] base0_0153_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0153_chunk0 : Leaf.unkPartM base0_0153_leaf base0_0153_leafM (List.take 32 base0_0153_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0153_chunk1 : Leaf.unkPartM base0_0153_leaf base0_0153_leafM (List.take 32 (List.drop 32 base0_0153_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0153_chunk2 : Leaf.unkPartM base0_0153_leaf base0_0153_leafM (List.take 32 (List.drop 64 base0_0153_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0153_chunk3 : Leaf.unkPartM base0_0153_leaf base0_0153_leafM (List.take 32 (List.drop 96 base0_0153_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0153_chunk4 : Leaf.unkPartM base0_0153_leaf base0_0153_leafM (List.take 32 (List.drop 128 base0_0153_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0153_rest : Leaf.restPart base0_0153 base0_0153_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0153_checked : Leaf.check base0_0153 [] base0_0153_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0153) (ok := base0_0153_leaf) (chunks := [(List.take 32 base0_0153_U), (List.take 32 (List.drop 32 base0_0153_U)), (List.take 32 (List.drop 64 base0_0153_U)), (List.take 32 (List.drop 96 base0_0153_U)), (List.take 32 (List.drop 128 base0_0153_U))]) base0_0153_ok rfl ?_ base0_0153_leafM_ok ?_ base0_0153_rest
  · rw [base0_0153_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0153_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0153_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0153_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0153_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0153_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 154. A private group that is empty is not listed. -/
def base0_0154 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 3}, {1, 4}, {2, 4}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0154_nz : NeZero base0_0154.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0154_U : List (Fin base0_0154.n × Fin base0_0154.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base0_0154_unknowns : base0_0154.unknownList = base0_0154_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0154_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 3 6), 1), (.pos (.floor {1} [0, 2]), 1),
    (.pos (.floor {2, 5} [0, 3, 6, 12]), 1), (.pos (.contact 0 1), 1), (.pos (.sees 0 3 [4, 7, 9, 13]), 1),
    (.pos (.sees 0 4 [5, 8, 10, 11, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0154_leafM : List (List ℕ) :=
  [[], [], [5], [4169], [], [8848], [19744]]

/-- The masks are those of the entries. -/
theorem base0_0154_leafM_ok : base0_0154_leafM = base0_0154_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0154_plainE : base0_0154.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0154_inj : Function.Injective base0_0154.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0154_ok : Leaf.okPart base0_0154 [] base0_0154_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0154_chunk0 : Leaf.unkPartM base0_0154_leaf base0_0154_leafM (List.take 32 base0_0154_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0154_chunk1 : Leaf.unkPartM base0_0154_leaf base0_0154_leafM (List.take 32 (List.drop 32 base0_0154_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0154_chunk2 : Leaf.unkPartM base0_0154_leaf base0_0154_leafM (List.take 32 (List.drop 64 base0_0154_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0154_chunk3 : Leaf.unkPartM base0_0154_leaf base0_0154_leafM (List.take 32 (List.drop 96 base0_0154_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0154_chunk4 : Leaf.unkPartM base0_0154_leaf base0_0154_leafM (List.take 32 (List.drop 128 base0_0154_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0154_rest : Leaf.restPart base0_0154 base0_0154_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0154_checked : Leaf.check base0_0154 [] base0_0154_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0154) (ok := base0_0154_leaf) (chunks := [(List.take 32 base0_0154_U), (List.take 32 (List.drop 32 base0_0154_U)), (List.take 32 (List.drop 64 base0_0154_U)), (List.take 32 (List.drop 96 base0_0154_U)), (List.take 32 (List.drop 128 base0_0154_U))]) base0_0154_ok rfl ?_ base0_0154_leafM_ok ?_ base0_0154_rest
  · rw [base0_0154_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0154_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0154_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0154_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0154_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0154_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 155. A private group that is empty is not listed. -/
def base0_0155 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 3}, {1, 4}, {2, 5}, {3, 4}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 2, 1, 3, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0155_nz : NeZero base0_0155.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0155_U : List (Fin base0_0155.n × Fin base0_0155.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (11 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (4 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((11 : Fin 14), (12 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (6 : Fin 14)), ((12 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base0_0155_unknowns : base0_0155.unknownList = base0_0155_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0155_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 6), 1), (.pos (.paircap 3 6), 1), (.pos (.impossibleFloor {2, 5} [0, 3, 6, 11]), 2),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9]), 1), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 11]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 11]), 1),
    (.pos (.floor {0, 1, 4, 5} [0, 1, 2, 5, 6, 8, 10, 13]), 1), (.pos (.sees 0 3 [4, 7, 9, 12]), 1), (.pos (.sees 0 4 [5, 8, 10, 12, 13]), 1),
    (.pos (.sees 6 3 [4, 7, 9, 12]), 1), (.pos (.sees 12 0 [1, 7, 8]), 1), (.pos (.sees 12 1 [2, 9, 10]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0155_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [663], [2123], [2125], [9575], [4752], [13600], [4752], [386], [1540]]

/-- The masks are those of the entries. -/
theorem base0_0155_leafM_ok : base0_0155_leafM = base0_0155_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0155_plainE : base0_0155.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0155_inj : Function.Injective base0_0155.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0155_ok : Leaf.okPart base0_0155 [] base0_0155_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0155_chunk0 : Leaf.unkPartM base0_0155_leaf base0_0155_leafM (List.take 32 base0_0155_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0155_chunk1 : Leaf.unkPartM base0_0155_leaf base0_0155_leafM (List.take 32 (List.drop 32 base0_0155_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0155_chunk2 : Leaf.unkPartM base0_0155_leaf base0_0155_leafM (List.take 32 (List.drop 64 base0_0155_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0155_chunk3 : Leaf.unkPartM base0_0155_leaf base0_0155_leafM (List.take 32 (List.drop 96 base0_0155_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0155_chunk4 : Leaf.unkPartM base0_0155_leaf base0_0155_leafM (List.take 32 (List.drop 128 base0_0155_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0155_rest : Leaf.restPart base0_0155 base0_0155_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0155_checked : Leaf.check base0_0155 [] base0_0155_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0155) (ok := base0_0155_leaf) (chunks := [(List.take 32 base0_0155_U), (List.take 32 (List.drop 32 base0_0155_U)), (List.take 32 (List.drop 64 base0_0155_U)), (List.take 32 (List.drop 96 base0_0155_U)), (List.take 32 (List.drop 128 base0_0155_U))]) base0_0155_ok rfl ?_ base0_0155_leafM_ok ?_ base0_0155_rest
  · rw [base0_0155_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0155_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0155_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0155_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0155_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0155_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 156. A private group that is empty is not listed. -/
def base0_0156 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 3}, {1, 5}, {2, 3}, {2, 4}, {2, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 2, 1, 1, 1, 1, 2], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0156_nz : NeZero base0_0156.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0156_U : List (Fin base0_0156.n × Fin base0_0156.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (12 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (14 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15)), ((14 : Fin 15), (11 : Fin 15))]

theorem base0_0156_unknowns : base0_0156.unknownList = base0_0156_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0156_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 6), (.pos (.cap 1), 1), (.pos (.cap 2), 2),
    (.pos (.cap 3), 2), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.cap 6), 2), (.pos (.paircap 5 13), 1), (.pos (.floor {0, 4} [0, 1, 5, 8]), 1),
    (.pos (.floor {1, 5} [0, 2, 6, 10]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 11]), 1),
    (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8, 12]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 11]), 2), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 10, 13]), 2),
    (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 10, 14]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 13, 14]), 2), (.pos (.contact 0 1), 3),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1), (.pos (.pair 1 2 (none : Option (Fin 15))), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.nosilent 0 8 1 5), 3), (.pos (.pair 1 6 (none : Option (Fin 15))), 2),
    (.pos (.pair 2 5 (none : Option (Fin 15))), 1), (.pos (.sees 0 3 [4, 7, 9, 11]), 3), (.pos (.sees 0 4 [5, 8, 12, 14]), 1),
    (.pos (.sees 0 5 [6, 10, 13, 14]), 2), (.pos (.sees 1 5 [6, 10, 13, 14]), 1), (.pos (.sees 2 0 [1, 7, 8]), 1),
    (.pos (.sees 2 4 [5, 8, 12, 14]), 1), (.pos (.sees 3 0 [1, 7, 8]), 1), (.pos (.sees 4 4 [5, 8, 12, 14]), 1),
    (.pos (.sees 5 3 [4, 7, 9, 11]), 1), (.pos (.sees 6 3 [4, 7, 9, 11]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0156_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [291], [1093], [663], [2203], [4395], [2589], [9293], [17509], [28777], [], [], [], [], [], [], [], [], [2704], [20768], [25664], [25664], [386], [20768], [386], [20768], [2704], [2704]]

/-- The masks are those of the entries. -/
theorem base0_0156_leafM_ok : base0_0156_leafM = base0_0156_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0156_plainE : base0_0156.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0156_inj : Function.Injective base0_0156.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0156_ok : Leaf.okPart base0_0156 [] base0_0156_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0156_chunk0 : Leaf.unkPartM base0_0156_leaf base0_0156_leafM (List.take 32 base0_0156_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0156_chunk1 : Leaf.unkPartM base0_0156_leaf base0_0156_leafM (List.take 32 (List.drop 32 base0_0156_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0156_chunk2 : Leaf.unkPartM base0_0156_leaf base0_0156_leafM (List.take 32 (List.drop 64 base0_0156_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0156_chunk3 : Leaf.unkPartM base0_0156_leaf base0_0156_leafM (List.take 32 (List.drop 96 base0_0156_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0156_chunk4 : Leaf.unkPartM base0_0156_leaf base0_0156_leafM (List.take 32 (List.drop 128 base0_0156_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0156_rest : Leaf.restPart base0_0156 base0_0156_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0156_checked : Leaf.check base0_0156 [] base0_0156_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0156) (ok := base0_0156_leaf) (chunks := [(List.take 32 base0_0156_U), (List.take 32 (List.drop 32 base0_0156_U)), (List.take 32 (List.drop 64 base0_0156_U)), (List.take 32 (List.drop 96 base0_0156_U)), (List.take 32 (List.drop 128 base0_0156_U))]) base0_0156_ok rfl ?_ base0_0156_leafM_ok ?_ base0_0156_rest
  · rw [base0_0156_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0156_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0156_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0156_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0156_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0156_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 157. A private group that is empty is not listed. -/
def base0_0157 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 3}, {1, 5}, {2, 4}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 2, 1, 2, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0157_nz : NeZero base0_0157.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0157_U : List (Fin base0_0157.n × Fin base0_0157.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base0_0157_unknowns : base0_0157.unknownList = base0_0157_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0157_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 2 4), 1), (.pos (.paircap 3 5), 1),
    (.pos (.floor {1, 3} [0, 2, 4, 9]), 1), (.pos (.floor {2, 4} [0, 3, 5, 11]), 1), (.pos (.contact 0 1), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.nosilent 0 8 1 5), 1), (.pos (.sees 0 5 [6, 10, 12, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0157_leafM : List (List ℕ) :=
  [[], [], [], [533], [2089], [], [], [], [29760]]

/-- The masks are those of the entries. -/
theorem base0_0157_leafM_ok : base0_0157_leafM = base0_0157_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0157_plainE : base0_0157.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0157_inj : Function.Injective base0_0157.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0157_ok : Leaf.okPart base0_0157 [] base0_0157_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0157_chunk0 : Leaf.unkPartM base0_0157_leaf base0_0157_leafM (List.take 32 base0_0157_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0157_chunk1 : Leaf.unkPartM base0_0157_leaf base0_0157_leafM (List.take 32 (List.drop 32 base0_0157_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0157_chunk2 : Leaf.unkPartM base0_0157_leaf base0_0157_leafM (List.take 32 (List.drop 64 base0_0157_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0157_chunk3 : Leaf.unkPartM base0_0157_leaf base0_0157_leafM (List.take 32 (List.drop 96 base0_0157_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0157_chunk4 : Leaf.unkPartM base0_0157_leaf base0_0157_leafM (List.take 32 (List.drop 128 base0_0157_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0157_rest : Leaf.restPart base0_0157 base0_0157_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0157_checked : Leaf.check base0_0157 [] base0_0157_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0157) (ok := base0_0157_leaf) (chunks := [(List.take 32 base0_0157_U), (List.take 32 (List.drop 32 base0_0157_U)), (List.take 32 (List.drop 64 base0_0157_U)), (List.take 32 (List.drop 96 base0_0157_U)), (List.take 32 (List.drop 128 base0_0157_U))]) base0_0157_ok rfl ?_ base0_0157_leafM_ok ?_ base0_0157_rest
  · rw [base0_0157_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0157_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0157_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0157_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0157_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0157_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 158. A private group that is empty is not listed. -/
def base0_0158 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 3}, {1, 5}, {2, 4}, {2, 5}, {3, 4}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0158_nz : NeZero base0_0158.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0158_U : List (Fin base0_0158.n × Fin base0_0158.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (7 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (2 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((13 : Fin 15), (12 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base0_0158_unknowns : base0_0158.unknownList = base0_0158_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0158_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.floor {1, 2} [0, 2, 3]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9]), 1),
    (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8, 11]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 10, 12]), 1), (.pos (.contact 0 1), 1),
    (.pos (.pair 1 2 (none : Option (Fin 15))), 1), (.pos (.pair 1 3 (none : Option (Fin 15))), 1), (.pos (.sees 0 3 [4, 7, 9, 13]), 1),
    (.pos (.sees 0 4 [5, 8, 11, 13, 14]), 1), (.pos (.sees 0 5 [6, 10, 12, 14]), 1), (.pos (.sees 1 5 [6, 10, 12, 14]), 1),
    (.pos (.sees 2 4 [5, 8, 11, 13, 14]), 1), (.pos (.sees 3 3 [4, 7, 9, 13]), 1), (.pos (.sees 13 0 [1, 7, 8]), 1),
    (.pos (.sees 14 2 [3, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0158_leafM : List (List ℕ) :=
  [[], [], [], [], [13], [663], [2347], [5197], [], [], [], [8848], [26912], [21568], [21568], [26912], [8848], [386], [6152]]

/-- The masks are those of the entries. -/
theorem base0_0158_leafM_ok : base0_0158_leafM = base0_0158_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0158_plainE : base0_0158.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0158_inj : Function.Injective base0_0158.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0158_ok : Leaf.okPart base0_0158 [] base0_0158_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0158_chunk0 : Leaf.unkPartM base0_0158_leaf base0_0158_leafM (List.take 32 base0_0158_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0158_chunk1 : Leaf.unkPartM base0_0158_leaf base0_0158_leafM (List.take 32 (List.drop 32 base0_0158_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0158_chunk2 : Leaf.unkPartM base0_0158_leaf base0_0158_leafM (List.take 32 (List.drop 64 base0_0158_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0158_chunk3 : Leaf.unkPartM base0_0158_leaf base0_0158_leafM (List.take 32 (List.drop 96 base0_0158_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0158_chunk4 : Leaf.unkPartM base0_0158_leaf base0_0158_leafM (List.take 32 (List.drop 128 base0_0158_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0158_rest : Leaf.restPart base0_0158 base0_0158_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0158_checked : Leaf.check base0_0158 [] base0_0158_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0158) (ok := base0_0158_leaf) (chunks := [(List.take 32 base0_0158_U), (List.take 32 (List.drop 32 base0_0158_U)), (List.take 32 (List.drop 64 base0_0158_U)), (List.take 32 (List.drop 96 base0_0158_U)), (List.take 32 (List.drop 128 base0_0158_U))]) base0_0158_ok rfl ?_ base0_0158_leafM_ok ?_ base0_0158_rest
  · rw [base0_0158_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0158_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0158_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0158_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0158_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0158_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 159. A private group that is empty is not listed. -/
def base0_0159 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {0, 4}, {1, 3}, {1, 4}, {1, 5}, {2, 3}, {2, 4}, {2, 5}, {3, 5}, {4, 5}],
   [8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base0_0159_nz : NeZero base0_0159.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base0_0159_U : List (Fin base0_0159.n × Fin base0_0159.n) :=
  [((0 : Fin 17), (0 : Fin 17)), ((0 : Fin 17), (1 : Fin 17)), ((0 : Fin 17), (2 : Fin 17)), ((0 : Fin 17), (3 : Fin 17)), ((0 : Fin 17), (4 : Fin 17)), ((0 : Fin 17), (5 : Fin 17)), ((0 : Fin 17), (6 : Fin 17)), ((0 : Fin 17), (7 : Fin 17)), ((0 : Fin 17), (8 : Fin 17)), ((0 : Fin 17), (9 : Fin 17)), ((0 : Fin 17), (10 : Fin 17)), ((0 : Fin 17), (11 : Fin 17)), ((0 : Fin 17), (12 : Fin 17)), ((0 : Fin 17), (13 : Fin 17)), ((0 : Fin 17), (14 : Fin 17)), ((0 : Fin 17), (15 : Fin 17)), ((0 : Fin 17), (16 : Fin 17)), ((1 : Fin 17), (0 : Fin 17)), ((1 : Fin 17), (2 : Fin 17)), ((1 : Fin 17), (3 : Fin 17)), ((1 : Fin 17), (4 : Fin 17)), ((1 : Fin 17), (5 : Fin 17)), ((1 : Fin 17), (6 : Fin 17)), ((1 : Fin 17), (9 : Fin 17)), ((1 : Fin 17), (10 : Fin 17)), ((1 : Fin 17), (11 : Fin 17)), ((1 : Fin 17), (12 : Fin 17)), ((1 : Fin 17), (13 : Fin 17)), ((1 : Fin 17), (14 : Fin 17)), ((1 : Fin 17), (15 : Fin 17)), ((1 : Fin 17), (16 : Fin 17)), ((2 : Fin 17), (0 : Fin 17)), ((2 : Fin 17), (1 : Fin 17)), ((2 : Fin 17), (3 : Fin 17)), ((2 : Fin 17), (4 : Fin 17)), ((2 : Fin 17), (5 : Fin 17)), ((2 : Fin 17), (6 : Fin 17)), ((2 : Fin 17), (7 : Fin 17)), ((2 : Fin 17), (8 : Fin 17)), ((2 : Fin 17), (12 : Fin 17)), ((2 : Fin 17), (13 : Fin 17)), ((2 : Fin 17), (14 : Fin 17)), ((2 : Fin 17), (15 : Fin 17)), ((2 : Fin 17), (16 : Fin 17)), ((3 : Fin 17), (0 : Fin 17)), ((3 : Fin 17), (1 : Fin 17)), ((3 : Fin 17), (2 : Fin 17)), ((3 : Fin 17), (4 : Fin 17)), ((3 : Fin 17), (5 : Fin 17)), ((3 : Fin 17), (6 : Fin 17)), ((3 : Fin 17), (7 : Fin 17)), ((3 : Fin 17), (8 : Fin 17)), ((3 : Fin 17), (9 : Fin 17)), ((3 : Fin 17), (10 : Fin 17)), ((3 : Fin 17), (11 : Fin 17)), ((3 : Fin 17), (15 : Fin 17)), ((3 : Fin 17), (16 : Fin 17)), ((4 : Fin 17), (0 : Fin 17)), ((4 : Fin 17), (1 : Fin 17)), ((4 : Fin 17), (2 : Fin 17)), ((4 : Fin 17), (3 : Fin 17)), ((4 : Fin 17), (5 : Fin 17)), ((4 : Fin 17), (6 : Fin 17)), ((4 : Fin 17), (8 : Fin 17)), ((4 : Fin 17), (10 : Fin 17)), ((4 : Fin 17), (11 : Fin 17)), ((4 : Fin 17), (13 : Fin 17)), ((4 : Fin 17), (14 : Fin 17)), ((4 : Fin 17), (16 : Fin 17)), ((5 : Fin 17), (0 : Fin 17)), ((5 : Fin 17), (1 : Fin 17)), ((5 : Fin 17), (2 : Fin 17)), ((5 : Fin 17), (3 : Fin 17)), ((5 : Fin 17), (4 : Fin 17)), ((5 : Fin 17), (6 : Fin 17)), ((5 : Fin 17), (7 : Fin 17)), ((5 : Fin 17), (9 : Fin 17)), ((5 : Fin 17), (11 : Fin 17)), ((5 : Fin 17), (12 : Fin 17)), ((5 : Fin 17), (14 : Fin 17)), ((5 : Fin 17), (15 : Fin 17)), ((6 : Fin 17), (0 : Fin 17)), ((6 : Fin 17), (1 : Fin 17)), ((6 : Fin 17), (2 : Fin 17)), ((6 : Fin 17), (3 : Fin 17)), ((6 : Fin 17), (4 : Fin 17)), ((6 : Fin 17), (5 : Fin 17)), ((6 : Fin 17), (7 : Fin 17)), ((6 : Fin 17), (8 : Fin 17)), ((6 : Fin 17), (9 : Fin 17)), ((6 : Fin 17), (10 : Fin 17)), ((6 : Fin 17), (12 : Fin 17)), ((6 : Fin 17), (13 : Fin 17)), ((7 : Fin 17), (0 : Fin 17)), ((7 : Fin 17), (2 : Fin 17)), ((7 : Fin 17), (3 : Fin 17)), ((7 : Fin 17), (5 : Fin 17)), ((7 : Fin 17), (6 : Fin 17)), ((7 : Fin 17), (10 : Fin 17)), ((7 : Fin 17), (11 : Fin 17)), ((7 : Fin 17), (13 : Fin 17)), ((7 : Fin 17), (14 : Fin 17)), ((7 : Fin 17), (16 : Fin 17)), ((8 : Fin 17), (0 : Fin 17)), ((8 : Fin 17), (2 : Fin 17)), ((8 : Fin 17), (3 : Fin 17)), ((8 : Fin 17), (4 : Fin 17)), ((8 : Fin 17), (6 : Fin 17)), ((8 : Fin 17), (9 : Fin 17)), ((8 : Fin 17), (11 : Fin 17)), ((8 : Fin 17), (12 : Fin 17)), ((8 : Fin 17), (14 : Fin 17)), ((8 : Fin 17), (15 : Fin 17)), ((9 : Fin 17), (0 : Fin 17)), ((9 : Fin 17), (1 : Fin 17)), ((9 : Fin 17), (3 : Fin 17)), ((9 : Fin 17), (5 : Fin 17)), ((9 : Fin 17), (6 : Fin 17)), ((9 : Fin 17), (8 : Fin 17)), ((9 : Fin 17), (13 : Fin 17)), ((9 : Fin 17), (14 : Fin 17)), ((9 : Fin 17), (16 : Fin 17)), ((10 : Fin 17), (0 : Fin 17)), ((10 : Fin 17), (1 : Fin 17)), ((10 : Fin 17), (3 : Fin 17)), ((10 : Fin 17), (4 : Fin 17)), ((10 : Fin 17), (6 : Fin 17)), ((10 : Fin 17), (7 : Fin 17)), ((10 : Fin 17), (12 : Fin 17)), ((10 : Fin 17), (14 : Fin 17)), ((10 : Fin 17), (15 : Fin 17)), ((11 : Fin 17), (0 : Fin 17)), ((11 : Fin 17), (1 : Fin 17)), ((11 : Fin 17), (3 : Fin 17)), ((11 : Fin 17), (4 : Fin 17)), ((11 : Fin 17), (5 : Fin 17)), ((11 : Fin 17), (7 : Fin 17)), ((11 : Fin 17), (8 : Fin 17)), ((11 : Fin 17), (12 : Fin 17)), ((11 : Fin 17), (13 : Fin 17)), ((12 : Fin 17), (0 : Fin 17)), ((12 : Fin 17), (1 : Fin 17)), ((12 : Fin 17), (2 : Fin 17)), ((12 : Fin 17), (5 : Fin 17)), ((12 : Fin 17), (6 : Fin 17)), ((12 : Fin 17), (8 : Fin 17)), ((12 : Fin 17), (10 : Fin 17)), ((12 : Fin 17), (11 : Fin 17)), ((12 : Fin 17), (16 : Fin 17)), ((13 : Fin 17), (0 : Fin 17)), ((13 : Fin 17), (1 : Fin 17)), ((13 : Fin 17), (2 : Fin 17)), ((13 : Fin 17), (4 : Fin 17)), ((13 : Fin 17), (6 : Fin 17)), ((13 : Fin 17), (7 : Fin 17)), ((13 : Fin 17), (9 : Fin 17)), ((13 : Fin 17), (11 : Fin 17)), ((13 : Fin 17), (15 : Fin 17)), ((14 : Fin 17), (0 : Fin 17)), ((14 : Fin 17), (1 : Fin 17)), ((14 : Fin 17), (2 : Fin 17)), ((14 : Fin 17), (4 : Fin 17)), ((14 : Fin 17), (5 : Fin 17)), ((14 : Fin 17), (7 : Fin 17)), ((14 : Fin 17), (8 : Fin 17)), ((14 : Fin 17), (9 : Fin 17)), ((14 : Fin 17), (10 : Fin 17)), ((15 : Fin 17), (0 : Fin 17)), ((15 : Fin 17), (1 : Fin 17)), ((15 : Fin 17), (2 : Fin 17)), ((15 : Fin 17), (3 : Fin 17)), ((15 : Fin 17), (5 : Fin 17)), ((15 : Fin 17), (8 : Fin 17)), ((15 : Fin 17), (10 : Fin 17)), ((15 : Fin 17), (13 : Fin 17)), ((16 : Fin 17), (0 : Fin 17)), ((16 : Fin 17), (1 : Fin 17)), ((16 : Fin 17), (2 : Fin 17)), ((16 : Fin 17), (3 : Fin 17)), ((16 : Fin 17), (4 : Fin 17)), ((16 : Fin 17), (7 : Fin 17)), ((16 : Fin 17), (9 : Fin 17)), ((16 : Fin 17), (12 : Fin 17))]

theorem base0_0159_unknowns : base0_0159.unknownList = base0_0159_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base0_0159_leaf : List (Row 17 × ℤ) :=
  [
    (.pos (.cap 0), 7), (.pos (.cap 1), 1), (.pos (.cap 2), 2),
    (.pos (.cap 3), 2), (.pos (.cap 4), 2), (.pos (.cap 5), 2),
    (.pos (.cap 6), 2), (.pos (.paircap 9 14), 1), (.pos (.paircap 10 14), 1),
    (.pos (.paircap 11 12), 1), (.pos (.paircap 11 13), 1), (.pos (.floor {0, 3} [0, 1, 4, 7]), 1),
    (.pos (.floor {0, 4} [0, 1, 5, 8]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 8, 10]), 1),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 7, 12]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8, 13]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 12]), 1),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10, 13]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11, 15]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 10, 11, 16]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 12, 14, 15]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 13, 14, 16]), 1), (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 9, 11, 12, 14, 15]), 1),
    (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 10, 11, 13, 14, 16]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 6), 1),
    (.pos (.nosilent 0 7 1 4), 2), (.pos (.nosilent 0 8 1 5), 2), (.pos (.pair 4 6 (some 15 : Option (Fin 17))), 1),
    (.pos (.sees 0 1 [2, 9, 10, 11]), 1), (.pos (.sees 0 2 [3, 12, 13, 14]), 1), (.pos (.sees 0 3 [4, 7, 9, 12, 15]), 2),
    (.pos (.sees 0 4 [5, 8, 10, 13, 16]), 2), (.pos (.sees 0 5 [6, 11, 14, 15, 16]), 2), (.pos (.sees 1 5 [6, 11, 14, 15, 16]), 1),
    (.pos (.sees 2 0 [1, 7, 8]), 1), (.pos (.sees 3 0 [1, 7, 8]), 1), (.pos (.sees 4 4 [5, 8, 10, 13, 16]), 2),
    (.pos (.sees 5 3 [4, 7, 9, 12, 15]), 2), (.pos (.sees 6 0 [1, 7, 8]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base0_0159_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [147], [291], [663], [1319], [4251], [8491], [4637], [9261], [35413], [68709], [53337], [90217], [55901], [93293], [], [], [], [], [], [3588], [28680], [37520], [75040], [116800], [116800], [386], [386], [75040], [37520], [386]]

/-- The masks are those of the entries. -/
theorem base0_0159_leafM_ok : base0_0159_leafM = base0_0159_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base0_0159_plainE : base0_0159.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base0_0159_inj : Function.Injective base0_0159.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base0_0159_ok : Leaf.okPart base0_0159 [] base0_0159_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base0_0159_chunk0 : Leaf.unkPartM base0_0159_leaf base0_0159_leafM (List.take 32 base0_0159_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base0_0159_chunk1 : Leaf.unkPartM base0_0159_leaf base0_0159_leafM (List.take 32 (List.drop 32 base0_0159_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base0_0159_chunk2 : Leaf.unkPartM base0_0159_leaf base0_0159_leafM (List.take 32 (List.drop 64 base0_0159_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base0_0159_chunk3 : Leaf.unkPartM base0_0159_leaf base0_0159_leafM (List.take 32 (List.drop 96 base0_0159_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base0_0159_chunk4 : Leaf.unkPartM base0_0159_leaf base0_0159_leafM (List.take 32 (List.drop 128 base0_0159_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 5. -/
theorem base0_0159_chunk5 : Leaf.unkPartM base0_0159_leaf base0_0159_leafM (List.take 32 (List.drop 160 base0_0159_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base0_0159_rest : Leaf.restPart base0_0159 base0_0159_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base0_0159_checked : Leaf.check base0_0159 [] base0_0159_leaf = true := by
  refine Leaf.check_ofM (cfg := base0_0159) (ok := base0_0159_leaf) (chunks := [(List.take 32 base0_0159_U), (List.take 32 (List.drop 32 base0_0159_U)), (List.take 32 (List.drop 64 base0_0159_U)), (List.take 32 (List.drop 96 base0_0159_U)), (List.take 32 (List.drop 128 base0_0159_U)), (List.take 32 (List.drop 160 base0_0159_U))]) base0_0159_ok rfl ?_ base0_0159_leafM_ok ?_ base0_0159_rest
  · rw [base0_0159_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0159_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0159_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0159_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0159_chunk3
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base0_0159_chunk4
    rcases List.mem_singleton.mp hc with rfl
    exact base0_0159_chunk5

end Erdos151
