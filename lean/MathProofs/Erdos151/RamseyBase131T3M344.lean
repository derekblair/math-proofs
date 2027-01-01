import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 6880 to 6881 of the count triple (7, 19, 37) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 6880. A private group that is empty is not listed. -/
def base3_6880 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {1, 4}, {1, 5}, {4, 5}, {2, 3, 4}, {2, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_6880_nz : NeZero base3_6880.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base3_6880_U : List (Fin base3_6880.n × Fin base3_6880.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (8 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (14 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (9 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (5 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (6 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (3 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (14 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (13 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (4 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (6 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (11 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (5 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (10 : Fin 15))]

theorem base3_6880_unknowns : base3_6880.unknownList = base3_6880_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base3_6880_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 10), (.pos (.cap 2), 6), (.pos (.cap 5), 2),
    (.pos (.cap 6), 2), (.pos (.cap 10), 2), (.pos (.cap 11), 2),
    (.pos (.floor {2} [0, 3]), 3), (.pos (.floor {4} [0, 5]), 1), (.pos (.floor {0, 1} [0, 1, 2, 7]), 2),
    (.pos (.floor {1, 3} [0, 2, 4, 9]), 2), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 10]), 2), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 11]), 2),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 10]), 2), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11]), 2), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 10, 11, 12]), 4),
    (.pos (.contact 0 1), 4), (.pos (.contact 0 3), 4), (.pos (.contact 0 6), 1),
    (.pos (.nosilent 0 7 1 2), 4), (.pos (.nosilent 0 8 1 3), 7), (.pos (.sees 0 2 [3, 8, 13, 14]), 3),
    (.pos (.sees 0 3 [4, 9, 13, 14]), 4), (.pos (.sees 0 4 [5, 10, 12, 13]), 3), (.pos (.sees 0 5 [6, 11, 12, 14]), 3),
    (.pos (.sees 2 2 [3, 8, 13, 14]), 6), (.pos (.sees 5 2 [3, 8, 13, 14]), 2), (.pos (.sees 6 2 [3, 8, 13, 14]), 2),
    (.pos (.sees 10 2 [3, 8, 13, 14]), 2), (.pos (.sees 11 2 [3, 8, 13, 14]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base3_6880_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [9], [33], [135], [533], [1191], [2247], [1589], [2645], [7269], [], [], [], [], [], [24840], [25104], [13344], [22592], [24840], [24840], [24840], [24840], [24840]]

/-- The masks are those of the entries. -/
theorem base3_6880_leafM_ok : base3_6880_leafM = base3_6880_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_6880_plainE : base3_6880.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base3_6880_inj : Function.Injective base3_6880.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base3_6880_ok : Leaf.okPart base3_6880 [] base3_6880_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base3_6880_chunk0 : Leaf.unkPartM base3_6880_leaf base3_6880_leafM (List.take 32 base3_6880_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base3_6880_chunk1 : Leaf.unkPartM base3_6880_leaf base3_6880_leafM (List.take 32 (List.drop 32 base3_6880_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base3_6880_chunk2 : Leaf.unkPartM base3_6880_leaf base3_6880_leafM (List.take 32 (List.drop 64 base3_6880_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base3_6880_chunk3 : Leaf.unkPartM base3_6880_leaf base3_6880_leafM (List.take 32 (List.drop 96 base3_6880_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base3_6880_chunk4 : Leaf.unkPartM base3_6880_leaf base3_6880_leafM (List.take 32 (List.drop 128 base3_6880_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base3_6880_rest : Leaf.restPart base3_6880 base3_6880_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base3_6880_checked : Leaf.check base3_6880 [] base3_6880_leaf = true := by
  refine Leaf.check_ofM (cfg := base3_6880) (ok := base3_6880_leaf) (chunks := [(List.take 32 base3_6880_U), (List.take 32 (List.drop 32 base3_6880_U)), (List.take 32 (List.drop 64 base3_6880_U)), (List.take 32 (List.drop 96 base3_6880_U)), (List.take 32 (List.drop 128 base3_6880_U))]) base3_6880_ok rfl ?_ base3_6880_leafM_ok ?_ base3_6880_rest
  · rw [base3_6880_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6880_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6880_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6880_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base3_6880_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base3_6880_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 6881. A private group that is empty is not listed. -/
def base3_6881 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 3}, {3, 4}, {3, 5}, {1, 4, 5}, {2, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base3_6881_nz : NeZero base3_6881.n := ⟨by decide⟩

/-- The rows and integer multipliers of the leaf in which every vertex of the double has a blank neighbor. -/
def base3_6881_hit : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 4), 1), (.pos (.paircap 9 14), 1),
    (.pos (.paircap 10 13), 1), (.pos (.floor {1} [0, 2]), 2), (.pos (.floor {1, 3} [0, 2, 4, 9]), 1),
    (.pos (.floor {2, 3} [0, 3, 4, 10]), 1), (.pos (.floor {3, 4} [0, 4, 5, 11]), 1), (.pos (.floor {3, 5} [0, 4, 6, 12]), 1),
    (.pos (.contact 0 1), 3), (.pos (.contact 0 3), 2), (.pos (.contact 0 6), 1),
    (.pos (.nosilent 0 7 1 2), 3), (.pos (.nosilent 0 8 1 3), 3), (.pos (.sees 0 4 [5, 11, 13, 14]), 2),
    (.pos (.sees 0 5 [6, 12, 13, 14]), 1), (.pos (.sees 4 0 [1, 7, 8]), 1), (.pos (.sees 13 3 [4, 9, 10, 11, 12]), 1),
    (.pos (.sees 14 3 [4, 9, 10, 11, 12]), 1), (.pos (.hit 0 9), 2)
  ]

/-- The rows and integer multipliers of the leaf in which some vertex of the double has none. -/
def base3_6881_silent : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.floor {2} [0, 3]), 1),
    (.pos (.floor {2, 3} [0, 3, 4, 10]), 1), (.pos (.floor {3, 4} [0, 4, 5, 11]), 1), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 2),
    (.pos (.nosilent 0 8 1 3), 2), (.pos (.sees 0 5 [6, 12, 13, 14]), 2), (.pos (.sees 4 0 [1, 7, 8]), 1),
    (.pos (.sees 4 5 [6, 12, 13, 14]), 1), (.pos (.silent 0 9 [0, 2, 4, 9]), 1)
  ]

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base3_6881_plainE : base3_6881.plainE := by
  decide +kernel

/-- The alternative at the double {1, 3}. -/
def base3_6881_tree : Tree base3_6881.n :=
  .alt 0 (9 : Fin 15) ([0, 2, 4, 9] : List (Fin 15)) (.leaf base3_6881_hit) (.leaf base3_6881_silent)

/-- The alternative names the blank and a double. -/
theorem base3_6881_well : base3_6881_tree.wellFormed base3_6881 = true := by
  decide +kernel

/-- The kernel has checked the certificates of both leaves. -/
theorem base3_6881_checked : ∀ l ∈ base3_6881_tree.leaves base3_6881 [], Leaf.check base3_6881 l.1 l.2 = true :=
  List.all_eq_true.mp (by decide +kernel :
    ((base3_6881_tree.leaves base3_6881 []).all fun l => Leaf.check base3_6881 l.1 l.2) = true)

end Erdos151
