import MathProofs.Erdos151.RamseyClassFast

/-! Representatives 380 to 399 of the count triple (7, 19, 36) at 131 edges.
Every representative is a configuration with one leaf whose certificate the kernel
checks in parts: the entries, the unknowns in chunks (by the values of their positions and
the bit masks of their lists), and the remaining conditions. The unknowns are listed once;
the chunks are cuts of that list. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
representative 380. A private group that is empty is not listed. -/
def base2_0380 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {2, 5}, {3, 4}, {3, 5}, {1, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 2, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0380_nz : NeZero base2_0380.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0380_U : List (Fin base2_0380.n × Fin base2_0380.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (4 : Fin 13))]

theorem base2_0380_unknowns : base2_0380.unknownList = base2_0380_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0380_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.floor {2, 5} [0, 3, 6, 9]), 1), (.pos (.floor {3, 5} [0, 4, 6, 11]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.pair 1 6 (none : Option (Fin 13))), 1),
    (.pos (.sees 0 4 [5, 8, 10, 12]), 1), (.pos (.sees 6 1 [2, 7, 12]), 1), (.pos (.sees 6 4 [5, 8, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0380_leafM : List (List ℕ) :=
  [[], [], [], [585], [2129], [], [], [], [], [5408], [4228], [5408]]

/-- The masks are those of the entries. -/
theorem base2_0380_leafM_ok : base2_0380_leafM = base2_0380_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0380_plainE : base2_0380.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0380_inj : Function.Injective base2_0380.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0380_ok : Leaf.okPart base2_0380 [] base2_0380_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0380_chunk0 : Leaf.unkPartM base2_0380_leaf base2_0380_leafM (List.take 32 base2_0380_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0380_chunk1 : Leaf.unkPartM base2_0380_leaf base2_0380_leafM (List.take 32 (List.drop 32 base2_0380_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0380_chunk2 : Leaf.unkPartM base2_0380_leaf base2_0380_leafM (List.take 32 (List.drop 64 base2_0380_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0380_chunk3 : Leaf.unkPartM base2_0380_leaf base2_0380_leafM (List.take 32 (List.drop 96 base2_0380_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0380_rest : Leaf.restPart base2_0380 base2_0380_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0380_checked : Leaf.check base2_0380 [] base2_0380_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0380) (ok := base2_0380_leaf) (chunks := [(List.take 32 base2_0380_U), (List.take 32 (List.drop 32 base2_0380_U)), (List.take 32 (List.drop 64 base2_0380_U)), (List.take 32 (List.drop 96 base2_0380_U))]) base2_0380_ok rfl ?_ base2_0380_leafM_ok ?_ base2_0380_rest
  · rw [base2_0380_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0380_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0380_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0380_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0380_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 381. A private group that is empty is not listed. -/
def base2_0381 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 5}, {2, 3}, {4, 5}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0381_nz : NeZero base2_0381.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0381_U : List (Fin base2_0381.n × Fin base2_0381.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base2_0381_unknowns : base2_0381.unknownList = base2_0381_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0381_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 3), (.pos (.floor {0, 4} [0, 1, 5, 8]), 1), (.pos (.impossibleFloor {2, 3} [0, 3, 4, 10]), 3),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 8]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 10]), 1),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 10]), 1), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 11, 12]), 1), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 4), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.nosilent 0 10 3 4), 1), (.pos (.pair 3 5 (none : Option (Fin 13))), 1), (.pos (.pair 3 6 (none : Option (Fin 13))), 1),
    (.pos (.sees 0 5 [6, 9, 11, 12]), 2), (.pos (.sees 1 5 [6, 9, 11, 12]), 1), (.pos (.sees 3 4 [5, 8, 11, 12]), 1),
    (.pos (.sees 4 0 [1, 7, 8]), 1), (.pos (.sees 5 3 [4, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0381_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [291], [], [143], [423], [1051], [1053], [6773], [], [], [], [], [], [], [], [6720], [6720], [6432], [386], [5136]]

/-- The masks are those of the entries. -/
theorem base2_0381_leafM_ok : base2_0381_leafM = base2_0381_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0381_plainE : base2_0381.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0381_inj : Function.Injective base2_0381.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0381_ok : Leaf.okPart base2_0381 [] base2_0381_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0381_chunk0 : Leaf.unkPartM base2_0381_leaf base2_0381_leafM (List.take 32 base2_0381_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0381_chunk1 : Leaf.unkPartM base2_0381_leaf base2_0381_leafM (List.take 32 (List.drop 32 base2_0381_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0381_chunk2 : Leaf.unkPartM base2_0381_leaf base2_0381_leafM (List.take 32 (List.drop 64 base2_0381_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0381_chunk3 : Leaf.unkPartM base2_0381_leaf base2_0381_leafM (List.take 32 (List.drop 96 base2_0381_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0381_rest : Leaf.restPart base2_0381 base2_0381_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0381_checked : Leaf.check base2_0381 [] base2_0381_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0381) (ok := base2_0381_leaf) (chunks := [(List.take 32 base2_0381_U), (List.take 32 (List.drop 32 base2_0381_U)), (List.take 32 (List.drop 64 base2_0381_U)), (List.take 32 (List.drop 96 base2_0381_U))]) base2_0381_ok rfl ?_ base2_0381_leafM_ok ?_ base2_0381_rest
  · rw [base2_0381_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0381_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0381_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0381_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0381_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 382. A private group that is empty is not listed. -/
def base2_0382 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 5}, {2, 3}, {3, 5}, {4, 5}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0382_nz : NeZero base2_0382.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0382_U : List (Fin base2_0382.n × Fin base2_0382.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base2_0382_unknowns : base2_0382.unknownList = base2_0382_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0382_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 6), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {3, 5} [0, 4, 6, 11]), 1),
    (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 9]), 1), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 8, 12]), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 10 3 4), 1),
    (.pos (.sees 0 3 [4, 10, 11, 13]), 1), (.pos (.sees 0 4 [5, 8, 12, 13]), 1), (.pos (.sees 1 3 [4, 10, 11, 13]), 1),
    (.pos (.sees 6 2 [3, 10, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0382_leafM : List (List ℕ) :=
  [[], [], [], [], [11], [2129], [711], [4451], [], [], [], [], [11280], [12576], [11280], [9224]]

/-- The masks are those of the entries. -/
theorem base2_0382_leafM_ok : base2_0382_leafM = base2_0382_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0382_plainE : base2_0382.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0382_inj : Function.Injective base2_0382.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0382_ok : Leaf.okPart base2_0382 [] base2_0382_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0382_chunk0 : Leaf.unkPartM base2_0382_leaf base2_0382_leafM (List.take 32 base2_0382_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0382_chunk1 : Leaf.unkPartM base2_0382_leaf base2_0382_leafM (List.take 32 (List.drop 32 base2_0382_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0382_chunk2 : Leaf.unkPartM base2_0382_leaf base2_0382_leafM (List.take 32 (List.drop 64 base2_0382_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0382_chunk3 : Leaf.unkPartM base2_0382_leaf base2_0382_leafM (List.take 32 (List.drop 96 base2_0382_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0382_chunk4 : Leaf.unkPartM base2_0382_leaf base2_0382_leafM (List.take 32 (List.drop 128 base2_0382_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0382_rest : Leaf.restPart base2_0382 base2_0382_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0382_checked : Leaf.check base2_0382 [] base2_0382_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0382) (ok := base2_0382_leaf) (chunks := [(List.take 32 base2_0382_U), (List.take 32 (List.drop 32 base2_0382_U)), (List.take 32 (List.drop 64 base2_0382_U)), (List.take 32 (List.drop 96 base2_0382_U)), (List.take 32 (List.drop 128 base2_0382_U))]) base2_0382_ok rfl ?_ base2_0382_leafM_ok ?_ base2_0382_rest
  · rw [base2_0382_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0382_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0382_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0382_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0382_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0382_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 383. A private group that is empty is not listed. -/
def base2_0383 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 5}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0383_nz : NeZero base2_0383.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0383_U : List (Fin base2_0383.n × Fin base2_0383.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (7 : Fin 15))]

theorem base2_0383_unknowns : base2_0383.unknownList = base2_0383_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0383_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {0, 3} [0, 1, 4]), 1), (.pos (.floor {2, 3} [0, 3, 4, 10]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8, 11]), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 6), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.nosilent 0 10 3 4), 1),
    (.pos (.sees 0 4 [5, 8, 11, 13, 14]), 1), (.pos (.sees 0 5 [6, 9, 12, 13, 14]), 1), (.pos (.sees 1 5 [6, 9, 12, 13, 14]), 1),
    (.pos (.sees 3 5 [6, 9, 12, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0383_leafM : List (List ℕ) :=
  [[], [], [], [], [19], [1049], [143], [2347], [], [], [], [], [26912], [29248], [29248], [29248]]

/-- The masks are those of the entries. -/
theorem base2_0383_leafM_ok : base2_0383_leafM = base2_0383_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0383_plainE : base2_0383.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0383_inj : Function.Injective base2_0383.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0383_ok : Leaf.okPart base2_0383 [] base2_0383_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0383_chunk0 : Leaf.unkPartM base2_0383_leaf base2_0383_leafM (List.take 32 base2_0383_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0383_chunk1 : Leaf.unkPartM base2_0383_leaf base2_0383_leafM (List.take 32 (List.drop 32 base2_0383_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0383_chunk2 : Leaf.unkPartM base2_0383_leaf base2_0383_leafM (List.take 32 (List.drop 64 base2_0383_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0383_chunk3 : Leaf.unkPartM base2_0383_leaf base2_0383_leafM (List.take 32 (List.drop 96 base2_0383_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0383_chunk4 : Leaf.unkPartM base2_0383_leaf base2_0383_leafM (List.take 32 (List.drop 128 base2_0383_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0383_rest : Leaf.restPart base2_0383 base2_0383_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0383_checked : Leaf.check base2_0383 [] base2_0383_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0383) (ok := base2_0383_leaf) (chunks := [(List.take 32 base2_0383_U), (List.take 32 (List.drop 32 base2_0383_U)), (List.take 32 (List.drop 64 base2_0383_U)), (List.take 32 (List.drop 96 base2_0383_U)), (List.take 32 (List.drop 128 base2_0383_U))]) base2_0383_ok rfl ?_ base2_0383_leafM_ok ?_ base2_0383_rest
  · rw [base2_0383_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0383_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0383_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0383_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0383_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0383_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 384. A private group that is empty is not listed. -/
def base2_0384 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 5}, {2, 3}, {3, 4}, {3, 5}, {4, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0384_nz : NeZero base2_0384.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0384_U : List (Fin base2_0384.n × Fin base2_0384.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (14 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (4 : Fin 15)), ((14 : Fin 15), (7 : Fin 15))]

theorem base2_0384_unknowns : base2_0384.unknownList = base2_0384_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0384_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.floor (∅ : Finset (Fin 6)) [0]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {2, 3} [0, 3, 4, 10]), 1), (.pos (.floor {3, 4} [0, 4, 5, 11]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 12]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 2), (.pos (.pair 1 4 (none : Option (Fin 15))), 1),
    (.pos (.nosilent 0 10 3 4), 1), (.pos (.sees 0 4 [5, 8, 11, 13, 14]), 1), (.pos (.sees 0 5 [6, 9, 12, 13, 14]), 1),
    (.pos (.sees 4 1 [2, 7, 9]), 1), (.pos (.sees 14 3 [4, 10, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0384_leafM : List (List ℕ) :=
  [[], [], [1], [], [1049], [2097], [4177], [], [], [], [], [], [], [26912], [29248], [644], [7184]]

/-- The masks are those of the entries. -/
theorem base2_0384_leafM_ok : base2_0384_leafM = base2_0384_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0384_plainE : base2_0384.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0384_inj : Function.Injective base2_0384.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0384_ok : Leaf.okPart base2_0384 [] base2_0384_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0384_chunk0 : Leaf.unkPartM base2_0384_leaf base2_0384_leafM (List.take 32 base2_0384_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0384_chunk1 : Leaf.unkPartM base2_0384_leaf base2_0384_leafM (List.take 32 (List.drop 32 base2_0384_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0384_chunk2 : Leaf.unkPartM base2_0384_leaf base2_0384_leafM (List.take 32 (List.drop 64 base2_0384_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0384_chunk3 : Leaf.unkPartM base2_0384_leaf base2_0384_leafM (List.take 32 (List.drop 96 base2_0384_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0384_chunk4 : Leaf.unkPartM base2_0384_leaf base2_0384_leafM (List.take 32 (List.drop 128 base2_0384_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0384_rest : Leaf.restPart base2_0384 base2_0384_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0384_checked : Leaf.check base2_0384 [] base2_0384_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0384) (ok := base2_0384_leaf) (chunks := [(List.take 32 base2_0384_U), (List.take 32 (List.drop 32 base2_0384_U)), (List.take 32 (List.drop 64 base2_0384_U)), (List.take 32 (List.drop 96 base2_0384_U)), (List.take 32 (List.drop 128 base2_0384_U))]) base2_0384_ok rfl ?_ base2_0384_leafM_ok ?_ base2_0384_rest
  · rw [base2_0384_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0384_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0384_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0384_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0384_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0384_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 385. A private group that is empty is not listed. -/
def base2_0385 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 5}, {2, 4}, {3, 5}, {4, 5}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0385_nz : NeZero base2_0385.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0385_U : List (Fin base2_0385.n × Fin base2_0385.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (11 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (10 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (7 : Fin 14)), ((13 : Fin 14), (9 : Fin 14))]

theorem base2_0385_unknowns : base2_0385.unknownList = base2_0385_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0385_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.floor {1, 5} [0, 2, 6, 9]), 1), (.pos (.floor {3, 5} [0, 4, 6, 11]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.pair 1 6 (none : Option (Fin 14))), 1),
    (.pos (.pair 3 6 (none : Option (Fin 14))), 1), (.pos (.sees 0 4 [5, 8, 10, 12, 13]), 1), (.pos (.sees 6 4 [5, 8, 10, 12, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0385_leafM : List (List ℕ) :=
  [[], [], [], [581], [2129], [], [], [], [], [], [13600], [13600]]

/-- The masks are those of the entries. -/
theorem base2_0385_leafM_ok : base2_0385_leafM = base2_0385_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0385_plainE : base2_0385.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0385_inj : Function.Injective base2_0385.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0385_ok : Leaf.okPart base2_0385 [] base2_0385_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0385_chunk0 : Leaf.unkPartM base2_0385_leaf base2_0385_leafM (List.take 32 base2_0385_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0385_chunk1 : Leaf.unkPartM base2_0385_leaf base2_0385_leafM (List.take 32 (List.drop 32 base2_0385_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0385_chunk2 : Leaf.unkPartM base2_0385_leaf base2_0385_leafM (List.take 32 (List.drop 64 base2_0385_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0385_chunk3 : Leaf.unkPartM base2_0385_leaf base2_0385_leafM (List.take 32 (List.drop 96 base2_0385_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0385_chunk4 : Leaf.unkPartM base2_0385_leaf base2_0385_leafM (List.take 32 (List.drop 128 base2_0385_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0385_rest : Leaf.restPart base2_0385 base2_0385_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0385_checked : Leaf.check base2_0385 [] base2_0385_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0385) (ok := base2_0385_leaf) (chunks := [(List.take 32 base2_0385_U), (List.take 32 (List.drop 32 base2_0385_U)), (List.take 32 (List.drop 64 base2_0385_U)), (List.take 32 (List.drop 96 base2_0385_U)), (List.take 32 (List.drop 128 base2_0385_U))]) base2_0385_ok rfl ?_ base2_0385_leafM_ok ?_ base2_0385_rest
  · rw [base2_0385_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0385_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0385_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0385_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0385_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0385_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 386. A private group that is empty is not listed. -/
def base2_0386 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 5}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {2, 3, 4}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0386_nz : NeZero base2_0386.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0386_U : List (Fin base2_0386.n × Fin base2_0386.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (13 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (10 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (11 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (10 : Fin 15)), ((8 : Fin 15), (12 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (11 : Fin 15)), ((9 : Fin 15), (14 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (5 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (8 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (3 : Fin 15)), ((11 : Fin 15), (6 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (9 : Fin 15)), ((11 : Fin 15), (10 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (5 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (4 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (6 : Fin 15)), ((14 : Fin 15), (7 : Fin 15)), ((14 : Fin 15), (9 : Fin 15))]

theorem base2_0386_unknowns : base2_0386.unknownList = base2_0386_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0386_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 6), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {1, 5} [0, 2, 6, 9]), 1), (.pos (.floor {2, 5} [0, 3, 6, 10]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 12]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 2), (.pos (.pair 1 6 (none : Option (Fin 15))), 1),
    (.pos (.sees 0 4 [5, 8, 11, 13, 14]), 2), (.pos (.sees 6 4 [5, 8, 11, 13, 14]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0386_leafM : List (List ℕ) :=
  [[], [], [17], [], [581], [1097], [4177], [], [], [], [], [], [26912], [26912]]

/-- The masks are those of the entries. -/
theorem base2_0386_leafM_ok : base2_0386_leafM = base2_0386_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0386_plainE : base2_0386.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0386_inj : Function.Injective base2_0386.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0386_ok : Leaf.okPart base2_0386 [] base2_0386_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0386_chunk0 : Leaf.unkPartM base2_0386_leaf base2_0386_leafM (List.take 32 base2_0386_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0386_chunk1 : Leaf.unkPartM base2_0386_leaf base2_0386_leafM (List.take 32 (List.drop 32 base2_0386_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0386_chunk2 : Leaf.unkPartM base2_0386_leaf base2_0386_leafM (List.take 32 (List.drop 64 base2_0386_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0386_chunk3 : Leaf.unkPartM base2_0386_leaf base2_0386_leafM (List.take 32 (List.drop 96 base2_0386_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0386_chunk4 : Leaf.unkPartM base2_0386_leaf base2_0386_leafM (List.take 32 (List.drop 128 base2_0386_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0386_rest : Leaf.restPart base2_0386 base2_0386_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0386_checked : Leaf.check base2_0386 [] base2_0386_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0386) (ok := base2_0386_leaf) (chunks := [(List.take 32 base2_0386_U), (List.take 32 (List.drop 32 base2_0386_U)), (List.take 32 (List.drop 64 base2_0386_U)), (List.take 32 (List.drop 96 base2_0386_U)), (List.take 32 (List.drop 128 base2_0386_U))]) base2_0386_ok rfl ?_ base2_0386_leafM_ok ?_ base2_0386_rest
  · rw [base2_0386_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0386_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0386_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0386_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0386_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0386_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 387. A private group that is empty is not listed. -/
def base2_0387 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 5}, {2, 4}, {3, 5}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0387_nz : NeZero base2_0387.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0387_U : List (Fin base2_0387.n × Fin base2_0387.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((1 : Fin 13), (12 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (12 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((7 : Fin 13), (12 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (2 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (3 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (5 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (1 : Fin 13)), ((12 : Fin 13), (2 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (7 : Fin 13))]

theorem base2_0387_unknowns : base2_0387.unknownList = base2_0387_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0387_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8, 10]), 1),
    (.pos (.contact 0 4), 1), (.pos (.pair 1 4 (none : Option (Fin 13))), 1), (.pos (.pair 3 4 (none : Option (Fin 13))), 1),
    (.pos (.sees 0 5 [6, 9, 11, 12]), 1), (.pos (.sees 1 5 [6, 9, 11, 12]), 1), (.pos (.sees 3 5 [6, 9, 11, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0387_leafM : List (List ℕ) :=
  [[], [], [], [], [143], [1323], [], [], [], [6720], [6720], [6720]]

/-- The masks are those of the entries. -/
theorem base2_0387_leafM_ok : base2_0387_leafM = base2_0387_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0387_plainE : base2_0387.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0387_inj : Function.Injective base2_0387.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0387_ok : Leaf.okPart base2_0387 [] base2_0387_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0387_chunk0 : Leaf.unkPartM base2_0387_leaf base2_0387_leafM (List.take 32 base2_0387_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0387_chunk1 : Leaf.unkPartM base2_0387_leaf base2_0387_leafM (List.take 32 (List.drop 32 base2_0387_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0387_chunk2 : Leaf.unkPartM base2_0387_leaf base2_0387_leafM (List.take 32 (List.drop 64 base2_0387_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0387_chunk3 : Leaf.unkPartM base2_0387_leaf base2_0387_leafM (List.take 32 (List.drop 96 base2_0387_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0387_rest : Leaf.restPart base2_0387 base2_0387_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0387_checked : Leaf.check base2_0387 [] base2_0387_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0387) (ok := base2_0387_leaf) (chunks := [(List.take 32 base2_0387_U), (List.take 32 (List.drop 32 base2_0387_U)), (List.take 32 (List.drop 64 base2_0387_U)), (List.take 32 (List.drop 96 base2_0387_U))]) base2_0387_ok rfl ?_ base2_0387_leafM_ok ?_ base2_0387_rest
  · rw [base2_0387_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0387_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0387_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0387_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0387_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 388. A private group that is empty is not listed. -/
def base2_0388 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 5}, {2, 4}, {3, 4}, {3, 5}, {2, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0388_nz : NeZero base2_0388.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0388_U : List (Fin base2_0388.n × Fin base2_0388.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((1 : Fin 14), (13 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (8 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (13 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (9 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (12 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((7 : Fin 14), (13 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (2 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (12 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (3 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (12 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (6 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (5 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (8 : Fin 14)), ((12 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (1 : Fin 14)), ((13 : Fin 14), (2 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (7 : Fin 14))]

theorem base2_0388_unknowns : base2_0388.unknownList = base2_0388_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0388_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.floor {1, 5} [0, 2, 6, 9]), 1), (.pos (.floor {3, 5} [0, 4, 6, 12]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 1), (.pos (.pair 1 6 (none : Option (Fin 14))), 1),
    (.pos (.pair 3 6 (none : Option (Fin 14))), 1), (.pos (.sees 0 4 [5, 8, 10, 11, 13]), 1), (.pos (.sees 6 4 [5, 8, 10, 11, 13]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0388_leafM : List (List ℕ) :=
  [[], [], [], [581], [4177], [], [], [], [], [], [11552], [11552]]

/-- The masks are those of the entries. -/
theorem base2_0388_leafM_ok : base2_0388_leafM = base2_0388_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0388_plainE : base2_0388.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0388_inj : Function.Injective base2_0388.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0388_ok : Leaf.okPart base2_0388 [] base2_0388_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0388_chunk0 : Leaf.unkPartM base2_0388_leaf base2_0388_leafM (List.take 32 base2_0388_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0388_chunk1 : Leaf.unkPartM base2_0388_leaf base2_0388_leafM (List.take 32 (List.drop 32 base2_0388_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0388_chunk2 : Leaf.unkPartM base2_0388_leaf base2_0388_leafM (List.take 32 (List.drop 64 base2_0388_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0388_chunk3 : Leaf.unkPartM base2_0388_leaf base2_0388_leafM (List.take 32 (List.drop 96 base2_0388_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0388_chunk4 : Leaf.unkPartM base2_0388_leaf base2_0388_leafM (List.take 32 (List.drop 128 base2_0388_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0388_rest : Leaf.restPart base2_0388 base2_0388_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0388_checked : Leaf.check base2_0388 [] base2_0388_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0388) (ok := base2_0388_leaf) (chunks := [(List.take 32 base2_0388_U), (List.take 32 (List.drop 32 base2_0388_U)), (List.take 32 (List.drop 64 base2_0388_U)), (List.take 32 (List.drop 96 base2_0388_U)), (List.take 32 (List.drop 128 base2_0388_U))]) base2_0388_ok rfl ?_ base2_0388_leafM_ok ?_ base2_0388_rest
  · rw [base2_0388_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0388_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0388_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0388_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0388_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0388_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 389. A private group that is empty is not listed. -/
def base2_0389 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 4}, {1, 5}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {3, 4, 5}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0389_nz : NeZero base2_0389.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0389_U : List (Fin base2_0389.n × Fin base2_0389.n) :=
  [((0 : Fin 15), (0 : Fin 15)), ((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (2 : Fin 15)), ((0 : Fin 15), (3 : Fin 15)), ((0 : Fin 15), (4 : Fin 15)), ((0 : Fin 15), (5 : Fin 15)), ((0 : Fin 15), (6 : Fin 15)), ((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((0 : Fin 15), (9 : Fin 15)), ((0 : Fin 15), (10 : Fin 15)), ((0 : Fin 15), (11 : Fin 15)), ((0 : Fin 15), (12 : Fin 15)), ((0 : Fin 15), (13 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (0 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((1 : Fin 15), (3 : Fin 15)), ((1 : Fin 15), (4 : Fin 15)), ((1 : Fin 15), (5 : Fin 15)), ((1 : Fin 15), (6 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((1 : Fin 15), (10 : Fin 15)), ((1 : Fin 15), (11 : Fin 15)), ((1 : Fin 15), (12 : Fin 15)), ((1 : Fin 15), (13 : Fin 15)), ((1 : Fin 15), (14 : Fin 15)), ((2 : Fin 15), (0 : Fin 15)), ((2 : Fin 15), (1 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((2 : Fin 15), (4 : Fin 15)), ((2 : Fin 15), (5 : Fin 15)), ((2 : Fin 15), (6 : Fin 15)), ((2 : Fin 15), (8 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((2 : Fin 15), (11 : Fin 15)), ((2 : Fin 15), (12 : Fin 15)), ((2 : Fin 15), (13 : Fin 15)), ((2 : Fin 15), (14 : Fin 15)), ((3 : Fin 15), (0 : Fin 15)), ((3 : Fin 15), (1 : Fin 15)), ((3 : Fin 15), (2 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((3 : Fin 15), (5 : Fin 15)), ((3 : Fin 15), (6 : Fin 15)), ((3 : Fin 15), (7 : Fin 15)), ((3 : Fin 15), (8 : Fin 15)), ((3 : Fin 15), (9 : Fin 15)), ((3 : Fin 15), (12 : Fin 15)), ((3 : Fin 15), (13 : Fin 15)), ((3 : Fin 15), (14 : Fin 15)), ((4 : Fin 15), (0 : Fin 15)), ((4 : Fin 15), (1 : Fin 15)), ((4 : Fin 15), (2 : Fin 15)), ((4 : Fin 15), (3 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((4 : Fin 15), (6 : Fin 15)), ((4 : Fin 15), (7 : Fin 15)), ((4 : Fin 15), (8 : Fin 15)), ((4 : Fin 15), (9 : Fin 15)), ((4 : Fin 15), (10 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (0 : Fin 15)), ((5 : Fin 15), (1 : Fin 15)), ((5 : Fin 15), (2 : Fin 15)), ((5 : Fin 15), (3 : Fin 15)), ((5 : Fin 15), (4 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((5 : Fin 15), (7 : Fin 15)), ((5 : Fin 15), (9 : Fin 15)), ((5 : Fin 15), (11 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (0 : Fin 15)), ((6 : Fin 15), (1 : Fin 15)), ((6 : Fin 15), (2 : Fin 15)), ((6 : Fin 15), (3 : Fin 15)), ((6 : Fin 15), (4 : Fin 15)), ((6 : Fin 15), (5 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((6 : Fin 15), (8 : Fin 15)), ((6 : Fin 15), (10 : Fin 15)), ((6 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (0 : Fin 15)), ((7 : Fin 15), (3 : Fin 15)), ((7 : Fin 15), (4 : Fin 15)), ((7 : Fin 15), (5 : Fin 15)), ((7 : Fin 15), (6 : Fin 15)), ((7 : Fin 15), (10 : Fin 15)), ((7 : Fin 15), (11 : Fin 15)), ((7 : Fin 15), (12 : Fin 15)), ((7 : Fin 15), (13 : Fin 15)), ((7 : Fin 15), (14 : Fin 15)), ((8 : Fin 15), (0 : Fin 15)), ((8 : Fin 15), (2 : Fin 15)), ((8 : Fin 15), (3 : Fin 15)), ((8 : Fin 15), (4 : Fin 15)), ((8 : Fin 15), (6 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((8 : Fin 15), (11 : Fin 15)), ((8 : Fin 15), (13 : Fin 15)), ((9 : Fin 15), (0 : Fin 15)), ((9 : Fin 15), (1 : Fin 15)), ((9 : Fin 15), (3 : Fin 15)), ((9 : Fin 15), (4 : Fin 15)), ((9 : Fin 15), (5 : Fin 15)), ((9 : Fin 15), (8 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((9 : Fin 15), (12 : Fin 15)), ((10 : Fin 15), (0 : Fin 15)), ((10 : Fin 15), (1 : Fin 15)), ((10 : Fin 15), (2 : Fin 15)), ((10 : Fin 15), (4 : Fin 15)), ((10 : Fin 15), (6 : Fin 15)), ((10 : Fin 15), (7 : Fin 15)), ((10 : Fin 15), (9 : Fin 15)), ((10 : Fin 15), (13 : Fin 15)), ((11 : Fin 15), (0 : Fin 15)), ((11 : Fin 15), (1 : Fin 15)), ((11 : Fin 15), (2 : Fin 15)), ((11 : Fin 15), (4 : Fin 15)), ((11 : Fin 15), (5 : Fin 15)), ((11 : Fin 15), (7 : Fin 15)), ((11 : Fin 15), (8 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (0 : Fin 15)), ((12 : Fin 15), (1 : Fin 15)), ((12 : Fin 15), (2 : Fin 15)), ((12 : Fin 15), (3 : Fin 15)), ((12 : Fin 15), (6 : Fin 15)), ((12 : Fin 15), (7 : Fin 15)), ((12 : Fin 15), (9 : Fin 15)), ((12 : Fin 15), (11 : Fin 15)), ((13 : Fin 15), (0 : Fin 15)), ((13 : Fin 15), (1 : Fin 15)), ((13 : Fin 15), (2 : Fin 15)), ((13 : Fin 15), (3 : Fin 15)), ((13 : Fin 15), (5 : Fin 15)), ((13 : Fin 15), (7 : Fin 15)), ((13 : Fin 15), (8 : Fin 15)), ((13 : Fin 15), (10 : Fin 15)), ((14 : Fin 15), (0 : Fin 15)), ((14 : Fin 15), (1 : Fin 15)), ((14 : Fin 15), (2 : Fin 15)), ((14 : Fin 15), (3 : Fin 15)), ((14 : Fin 15), (7 : Fin 15))]

theorem base2_0389_unknowns : base2_0389.unknownList = base2_0389_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0389_leaf : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 3), 1), (.pos (.cap 4), 1), (.pos (.cap 5), 1),
    (.pos (.cap 6), 1), (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 4), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8, 10]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 8, 12]), 1),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9, 11]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 13]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 12]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 2), 2), (.pos (.pair 1 6 (none : Option (Fin 15))), 1), (.pos (.pair 2 5 (none : Option (Fin 15))), 1),
    (.pos (.sees 0 4 [5, 8, 10, 12, 14]), 2), (.pos (.sees 0 5 [6, 9, 11, 13, 14]), 2), (.pos (.sees 1 5 [6, 9, 11, 13, 14]), 1),
    (.pos (.sees 2 4 [5, 8, 10, 12, 14]), 1), (.pos (.sees 5 5 [6, 9, 11, 13, 14]), 1), (.pos (.sees 6 4 [5, 8, 10, 12, 14]), 1),
    (.pos (.sees 14 2 [3, 10, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0389_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [143], [151], [1323], [4403], [2637], [8789], [5177], [10329], [], [], [], [], [], [21792], [27200], [27200], [21792], [27200], [21792], [3080]]

/-- The masks are those of the entries. -/
theorem base2_0389_leafM_ok : base2_0389_leafM = base2_0389_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0389_plainE : base2_0389.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0389_inj : Function.Injective base2_0389.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0389_ok : Leaf.okPart base2_0389 [] base2_0389_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0389_chunk0 : Leaf.unkPartM base2_0389_leaf base2_0389_leafM (List.take 32 base2_0389_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0389_chunk1 : Leaf.unkPartM base2_0389_leaf base2_0389_leafM (List.take 32 (List.drop 32 base2_0389_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0389_chunk2 : Leaf.unkPartM base2_0389_leaf base2_0389_leafM (List.take 32 (List.drop 64 base2_0389_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0389_chunk3 : Leaf.unkPartM base2_0389_leaf base2_0389_leafM (List.take 32 (List.drop 96 base2_0389_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0389_chunk4 : Leaf.unkPartM base2_0389_leaf base2_0389_leafM (List.take 32 (List.drop 128 base2_0389_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0389_rest : Leaf.restPart base2_0389 base2_0389_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0389_checked : Leaf.check base2_0389 [] base2_0389_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0389) (ok := base2_0389_leaf) (chunks := [(List.take 32 base2_0389_U), (List.take 32 (List.drop 32 base2_0389_U)), (List.take 32 (List.drop 64 base2_0389_U)), (List.take 32 (List.drop 96 base2_0389_U)), (List.take 32 (List.drop 128 base2_0389_U))]) base2_0389_ok rfl ?_ base2_0389_leafM_ok ?_ base2_0389_rest
  · rw [base2_0389_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0389_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0389_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0389_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0389_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0389_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 390. A private group that is empty is not listed. -/
def base2_0390 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 3}, {2, 3}, {4, 5}, {0, 1, 2}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 4, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0390_nz : NeZero base2_0390.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0390_U : List (Fin base2_0390.n × Fin base2_0390.n) :=
  [((0 : Fin 12), (0 : Fin 12)), ((0 : Fin 12), (1 : Fin 12)), ((0 : Fin 12), (2 : Fin 12)), ((0 : Fin 12), (3 : Fin 12)), ((0 : Fin 12), (4 : Fin 12)), ((0 : Fin 12), (5 : Fin 12)), ((0 : Fin 12), (6 : Fin 12)), ((0 : Fin 12), (7 : Fin 12)), ((0 : Fin 12), (8 : Fin 12)), ((0 : Fin 12), (9 : Fin 12)), ((0 : Fin 12), (10 : Fin 12)), ((0 : Fin 12), (11 : Fin 12)), ((1 : Fin 12), (0 : Fin 12)), ((1 : Fin 12), (2 : Fin 12)), ((1 : Fin 12), (3 : Fin 12)), ((1 : Fin 12), (4 : Fin 12)), ((1 : Fin 12), (5 : Fin 12)), ((1 : Fin 12), (6 : Fin 12)), ((1 : Fin 12), (8 : Fin 12)), ((1 : Fin 12), (9 : Fin 12)), ((1 : Fin 12), (10 : Fin 12)), ((2 : Fin 12), (0 : Fin 12)), ((2 : Fin 12), (1 : Fin 12)), ((2 : Fin 12), (3 : Fin 12)), ((2 : Fin 12), (4 : Fin 12)), ((2 : Fin 12), (5 : Fin 12)), ((2 : Fin 12), (6 : Fin 12)), ((2 : Fin 12), (7 : Fin 12)), ((2 : Fin 12), (9 : Fin 12)), ((2 : Fin 12), (10 : Fin 12)), ((3 : Fin 12), (0 : Fin 12)), ((3 : Fin 12), (1 : Fin 12)), ((3 : Fin 12), (2 : Fin 12)), ((3 : Fin 12), (4 : Fin 12)), ((3 : Fin 12), (5 : Fin 12)), ((3 : Fin 12), (6 : Fin 12)), ((3 : Fin 12), (7 : Fin 12)), ((3 : Fin 12), (8 : Fin 12)), ((3 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (0 : Fin 12)), ((4 : Fin 12), (1 : Fin 12)), ((4 : Fin 12), (2 : Fin 12)), ((4 : Fin 12), (3 : Fin 12)), ((4 : Fin 12), (5 : Fin 12)), ((4 : Fin 12), (6 : Fin 12)), ((4 : Fin 12), (10 : Fin 12)), ((4 : Fin 12), (11 : Fin 12)), ((5 : Fin 12), (0 : Fin 12)), ((5 : Fin 12), (1 : Fin 12)), ((5 : Fin 12), (2 : Fin 12)), ((5 : Fin 12), (3 : Fin 12)), ((5 : Fin 12), (4 : Fin 12)), ((5 : Fin 12), (6 : Fin 12)), ((5 : Fin 12), (7 : Fin 12)), ((5 : Fin 12), (8 : Fin 12)), ((5 : Fin 12), (9 : Fin 12)), ((5 : Fin 12), (11 : Fin 12)), ((6 : Fin 12), (0 : Fin 12)), ((6 : Fin 12), (1 : Fin 12)), ((6 : Fin 12), (2 : Fin 12)), ((6 : Fin 12), (3 : Fin 12)), ((6 : Fin 12), (4 : Fin 12)), ((6 : Fin 12), (5 : Fin 12)), ((6 : Fin 12), (7 : Fin 12)), ((6 : Fin 12), (8 : Fin 12)), ((6 : Fin 12), (9 : Fin 12)), ((6 : Fin 12), (11 : Fin 12)), ((7 : Fin 12), (0 : Fin 12)), ((7 : Fin 12), (2 : Fin 12)), ((7 : Fin 12), (3 : Fin 12)), ((7 : Fin 12), (5 : Fin 12)), ((7 : Fin 12), (6 : Fin 12)), ((7 : Fin 12), (10 : Fin 12)), ((8 : Fin 12), (0 : Fin 12)), ((8 : Fin 12), (1 : Fin 12)), ((8 : Fin 12), (3 : Fin 12)), ((8 : Fin 12), (5 : Fin 12)), ((8 : Fin 12), (6 : Fin 12)), ((8 : Fin 12), (10 : Fin 12)), ((9 : Fin 12), (0 : Fin 12)), ((9 : Fin 12), (1 : Fin 12)), ((9 : Fin 12), (2 : Fin 12)), ((9 : Fin 12), (5 : Fin 12)), ((9 : Fin 12), (6 : Fin 12)), ((9 : Fin 12), (10 : Fin 12)), ((10 : Fin 12), (0 : Fin 12)), ((10 : Fin 12), (1 : Fin 12)), ((10 : Fin 12), (2 : Fin 12)), ((10 : Fin 12), (3 : Fin 12)), ((10 : Fin 12), (4 : Fin 12)), ((10 : Fin 12), (7 : Fin 12)), ((10 : Fin 12), (8 : Fin 12)), ((10 : Fin 12), (9 : Fin 12)), ((10 : Fin 12), (11 : Fin 12)), ((11 : Fin 12), (0 : Fin 12)), ((11 : Fin 12), (4 : Fin 12)), ((11 : Fin 12), (5 : Fin 12)), ((11 : Fin 12), (6 : Fin 12)), ((11 : Fin 12), (10 : Fin 12))]

theorem base2_0390_unknowns : base2_0390.unknownList = base2_0390_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0390_leaf : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 4), 1), (.pos (.paircap 5 6), 3),
    (.pos (.floor {0, 3} [0, 1, 4, 7]), 1), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1), (.pos (.floor {2, 3} [0, 3, 4, 9]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 10]), 2), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10]), 1), (.pos (.impossibleFloor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8, 9, 11]), 3),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 2),
    (.pos (.nosilent 0 7 1 4), 2), (.pos (.nosilent 0 8 2 4), 2), (.pos (.nosilent 0 9 3 4), 2),
    (.pos (.sees 11 3 [4, 7, 8, 9]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0390_leafM : List (List ℕ) :=
  [[], [], [], [147], [277], [537], [1121], [1137], [], [], [], [], [], [], [], [912]]

/-- The masks are those of the entries. -/
theorem base2_0390_leafM_ok : base2_0390_leafM = base2_0390_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0390_plainE : base2_0390.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0390_inj : Function.Injective base2_0390.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0390_ok : Leaf.okPart base2_0390 [] base2_0390_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0390_chunk0 : Leaf.unkPartM base2_0390_leaf base2_0390_leafM (List.take 32 base2_0390_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0390_chunk1 : Leaf.unkPartM base2_0390_leaf base2_0390_leafM (List.take 32 (List.drop 32 base2_0390_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0390_chunk2 : Leaf.unkPartM base2_0390_leaf base2_0390_leafM (List.take 32 (List.drop 64 base2_0390_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0390_chunk3 : Leaf.unkPartM base2_0390_leaf base2_0390_leafM (List.take 32 (List.drop 96 base2_0390_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0390_rest : Leaf.restPart base2_0390 base2_0390_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0390_checked : Leaf.check base2_0390 [] base2_0390_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0390) (ok := base2_0390_leaf) (chunks := [(List.take 32 base2_0390_U), (List.take 32 (List.drop 32 base2_0390_U)), (List.take 32 (List.drop 64 base2_0390_U)), (List.take 32 (List.drop 96 base2_0390_U))]) base2_0390_ok rfl ?_ base2_0390_leafM_ok ?_ base2_0390_rest
  · rw [base2_0390_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0390_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0390_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0390_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0390_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 391. A private group that is empty is not listed. -/
def base2_0391 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 2}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0391_nz : NeZero base2_0391.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0391_U : List (Fin base2_0391.n × Fin base2_0391.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((10 : Fin 13), (12 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base2_0391_unknowns : base2_0391.unknownList = base2_0391_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0391_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.paircap 5 6), 2),
    (.pos (.paircap 5 10), 1), (.pos (.floor {0, 3} [0, 1, 4, 7]), 1), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1),
    (.pos (.floor {4, 5} [0, 5, 6, 11]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 2), (.pos (.nosilent 0 7 1 4), 1),
    (.pos (.nosilent 0 8 2 4), 1), (.pos (.sees 4 2 [3, 9, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0391_leafM : List (List ℕ) :=
  [[], [], [], [], [147], [277], [2145], [3185], [], [], [], [], [], [4616]]

/-- The masks are those of the entries. -/
theorem base2_0391_leafM_ok : base2_0391_leafM = base2_0391_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0391_plainE : base2_0391.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0391_inj : Function.Injective base2_0391.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0391_ok : Leaf.okPart base2_0391 [] base2_0391_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0391_chunk0 : Leaf.unkPartM base2_0391_leaf base2_0391_leafM (List.take 32 base2_0391_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0391_chunk1 : Leaf.unkPartM base2_0391_leaf base2_0391_leafM (List.take 32 (List.drop 32 base2_0391_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0391_chunk2 : Leaf.unkPartM base2_0391_leaf base2_0391_leafM (List.take 32 (List.drop 64 base2_0391_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0391_chunk3 : Leaf.unkPartM base2_0391_leaf base2_0391_leafM (List.take 32 (List.drop 96 base2_0391_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0391_rest : Leaf.restPart base2_0391 base2_0391_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0391_checked : Leaf.check base2_0391 [] base2_0391_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0391) (ok := base2_0391_leaf) (chunks := [(List.take 32 base2_0391_U), (List.take 32 (List.drop 32 base2_0391_U)), (List.take 32 (List.drop 64 base2_0391_U)), (List.take 32 (List.drop 96 base2_0391_U))]) base2_0391_ok rfl ?_ base2_0391_leafM_ok ?_ base2_0391_rest
  · rw [base2_0391_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0391_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0391_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0391_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0391_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 392. A private group that is empty is not listed. -/
def base2_0392 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 2}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 2, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0392_nz : NeZero base2_0392.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0392_U : List (Fin base2_0392.n × Fin base2_0392.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((10 : Fin 13), (12 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base2_0392_unknowns : base2_0392.unknownList = base2_0392_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0392_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 4), 1), (.pos (.floor {0, 3} [0, 1, 4, 7]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 10]), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.pair 2 4 (none : Option (Fin 13))), 1), (.pos (.pair 3 4 (none : Option (Fin 13))), 1), (.pos (.sees 0 4 [5, 8, 9, 11]), 1),
    (.pos (.sees 4 4 [5, 8, 9, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0392_leafM : List (List ℕ) :=
  [[], [], [147], [1105], [], [], [], [], [2848], [2848]]

/-- The masks are those of the entries. -/
theorem base2_0392_leafM_ok : base2_0392_leafM = base2_0392_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0392_plainE : base2_0392.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0392_inj : Function.Injective base2_0392.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0392_ok : Leaf.okPart base2_0392 [] base2_0392_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0392_chunk0 : Leaf.unkPartM base2_0392_leaf base2_0392_leafM (List.take 32 base2_0392_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0392_chunk1 : Leaf.unkPartM base2_0392_leaf base2_0392_leafM (List.take 32 (List.drop 32 base2_0392_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0392_chunk2 : Leaf.unkPartM base2_0392_leaf base2_0392_leafM (List.take 32 (List.drop 64 base2_0392_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0392_chunk3 : Leaf.unkPartM base2_0392_leaf base2_0392_leafM (List.take 32 (List.drop 96 base2_0392_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0392_rest : Leaf.restPart base2_0392 base2_0392_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0392_checked : Leaf.check base2_0392 [] base2_0392_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0392) (ok := base2_0392_leaf) (chunks := [(List.take 32 base2_0392_U), (List.take 32 (List.drop 32 base2_0392_U)), (List.take 32 (List.drop 64 base2_0392_U)), (List.take 32 (List.drop 96 base2_0392_U))]) base2_0392_ok rfl ?_ base2_0392_leafM_ok ?_ base2_0392_rest
  · rw [base2_0392_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0392_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0392_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0392_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0392_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 393. A private group that is empty is not listed. -/
def base2_0393 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0393_nz : NeZero base2_0393.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0393_U : List (Fin base2_0393.n × Fin base2_0393.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base2_0393_unknowns : base2_0393.unknownList = base2_0393_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0393_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.total), 4), (.pos (.cap 0), 25), (.pos (.cap 1), 4),
    (.pos (.cap 2), 4), (.pos (.cap 3), 4), (.pos (.cap 4), 7),
    (.pos (.cap 5), 9), (.pos (.cap 6), 9), (.pos (.cap 10), 1),
    (.pos (.cap 11), 1), (.pos (.cap 12), 3), (.pos (.cap 13), 1),
    (.pos (.paircap 7 8), 4), (.pos (.paircap 7 9), 4), (.pos (.paircap 7 12), 2),
    (.pos (.paircap 8 9), 4), (.pos (.paircap 8 11), 3), (.pos (.paircap 9 10), 3),
    (.pos (.paircap 10 13), 2), (.pos (.paircap 11 13), 2), (.pos (.floor {0, 3} [0, 1, 4, 7]), 6),
    (.pos (.floor {1, 4} [0, 2, 5, 8]), 5), (.pos (.floor {2, 5} [0, 3, 6, 9]), 5), (.pos (.floor {3, 4} [0, 4, 5, 10]), 4),
    (.pos (.floor {3, 5} [0, 4, 6, 11]), 4), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 13]), 4), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 12]), 2),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 10]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 11]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 8, 12]), 3),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9, 11]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 9, 12]), 3),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11, 12]), 5), (.pos (.floor {0, 3, 4, 5} [0, 1, 4, 5, 6, 7, 10, 11, 12]), 1), (.pos (.contact 0 1), 12),
    (.pos (.contact 0 2), 11), (.pos (.contact 0 3), 11), (.pos (.nosilent 0 7 1 4), 10),
    (.pos (.pair 1 5 (none : Option (Fin 14))), 2), (.pos (.pair 1 6 (none : Option (Fin 14))), 2), (.pos (.pair 2 4 (none : Option (Fin 14))), 3),
    (.pos (.pair 2 6 (none : Option (Fin 14))), 3), (.pos (.pair 3 4 (none : Option (Fin 14))), 3), (.pos (.pair 3 5 (none : Option (Fin 14))), 3),
    (.pos (.sees 0 3 [4, 7, 10, 11]), 4), (.pos (.sees 0 4 [5, 8, 10, 12]), 5), (.pos (.sees 0 5 [6, 9, 11, 12]), 5),
    (.pos (.sees 4 1 [2, 8, 13]), 2), (.pos (.sees 4 2 [3, 9, 13]), 2), (.pos (.sees 5 0 [1, 7, 13]), 4),
    (.pos (.sees 5 2 [3, 9, 13]), 2), (.pos (.sees 6 0 [1, 7, 13]), 4), (.pos (.sees 6 1 [2, 8, 13]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0393_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [147], [293], [585], [1073], [2129], [8207], [4195], [1333], [2133], [4453], [1081], [2649], [4713], [7281], [7411], [], [], [], [], [], [], [], [], [], [], [3216], [5408], [6720], [8452], [8712], [8322], [8712], [8322], [8452]]

/-- The masks are those of the entries. -/
theorem base2_0393_leafM_ok : base2_0393_leafM = base2_0393_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0393_plainE : base2_0393.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0393_inj : Function.Injective base2_0393.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0393_ok : Leaf.okPart base2_0393 [] base2_0393_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0393_chunk0 : Leaf.unkPartM base2_0393_leaf base2_0393_leafM (List.take 32 base2_0393_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0393_chunk1 : Leaf.unkPartM base2_0393_leaf base2_0393_leafM (List.take 32 (List.drop 32 base2_0393_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0393_chunk2 : Leaf.unkPartM base2_0393_leaf base2_0393_leafM (List.take 32 (List.drop 64 base2_0393_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0393_chunk3 : Leaf.unkPartM base2_0393_leaf base2_0393_leafM (List.take 32 (List.drop 96 base2_0393_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0393_chunk4 : Leaf.unkPartM base2_0393_leaf base2_0393_leafM (List.take 32 (List.drop 128 base2_0393_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0393_rest : Leaf.restPart base2_0393 base2_0393_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0393_checked : Leaf.check base2_0393 [] base2_0393_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0393) (ok := base2_0393_leaf) (chunks := [(List.take 32 base2_0393_U), (List.take 32 (List.drop 32 base2_0393_U)), (List.take 32 (List.drop 64 base2_0393_U)), (List.take 32 (List.drop 96 base2_0393_U)), (List.take 32 (List.drop 128 base2_0393_U))]) base2_0393_ok rfl ?_ base2_0393_leafM_ok ?_ base2_0393_rest
  · rw [base2_0393_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0393_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0393_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0393_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0393_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0393_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 394. A private group that is empty is not listed. -/
def base2_0394 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 4}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 2}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 3, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0394_nz : NeZero base2_0394.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0394_U : List (Fin base2_0394.n × Fin base2_0394.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (7 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((4 : Fin 13), (12 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (4 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((10 : Fin 13), (12 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (4 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base2_0394_unknowns : base2_0394.unknownList = base2_0394_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0394_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.paircap 4 6), 1), (.pos (.floor {1} [0, 2]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 3), 1),
    (.pos (.sees 0 4 [5, 7, 8, 9, 11]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0394_leafM : List (List ℕ) :=
  [[], [], [5], [1105], [], [], [2976]]

/-- The masks are those of the entries. -/
theorem base2_0394_leafM_ok : base2_0394_leafM = base2_0394_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0394_plainE : base2_0394.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0394_inj : Function.Injective base2_0394.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0394_ok : Leaf.okPart base2_0394 [] base2_0394_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0394_chunk0 : Leaf.unkPartM base2_0394_leaf base2_0394_leafM (List.take 32 base2_0394_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0394_chunk1 : Leaf.unkPartM base2_0394_leaf base2_0394_leafM (List.take 32 (List.drop 32 base2_0394_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0394_chunk2 : Leaf.unkPartM base2_0394_leaf base2_0394_leafM (List.take 32 (List.drop 64 base2_0394_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0394_chunk3 : Leaf.unkPartM base2_0394_leaf base2_0394_leafM (List.take 32 (List.drop 96 base2_0394_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0394_rest : Leaf.restPart base2_0394 base2_0394_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0394_checked : Leaf.check base2_0394 [] base2_0394_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0394) (ok := base2_0394_leaf) (chunks := [(List.take 32 base2_0394_U), (List.take 32 (List.drop 32 base2_0394_U)), (List.take 32 (List.drop 64 base2_0394_U)), (List.take 32 (List.drop 96 base2_0394_U))]) base2_0394_ok rfl ?_ base2_0394_leafM_ok ?_ base2_0394_rest
  · rw [base2_0394_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0394_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0394_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0394_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0394_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 395. A private group that is empty is not listed. -/
def base2_0395 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0395_nz : NeZero base2_0395.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0395_U : List (Fin base2_0395.n × Fin base2_0395.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (10 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (7 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((4 : Fin 14), (13 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (9 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (10 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (4 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (11 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (9 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (5 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (8 : Fin 14)), ((9 : Fin 14), (10 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (3 : Fin 14)), ((10 : Fin 14), (6 : Fin 14)), ((10 : Fin 14), (9 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (7 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (13 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (4 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (11 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base2_0395_unknowns : base2_0395.unknownList = base2_0395_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0395_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.floor {2, 5} [0, 3, 6, 9]), 1),
    (.pos (.floor {3, 5} [0, 4, 6, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.pair 1 6 (none : Option (Fin 14))), 1), (.pos (.pair 2 6 (none : Option (Fin 14))), 1), (.pos (.sees 0 4 [5, 7, 8, 10, 12]), 1),
    (.pos (.sees 6 4 [5, 7, 8, 10, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0395_leafM : List (List ℕ) :=
  [[], [], [585], [2129], [], [], [], [], [5536], [5536]]

/-- The masks are those of the entries. -/
theorem base2_0395_leafM_ok : base2_0395_leafM = base2_0395_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0395_plainE : base2_0395.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0395_inj : Function.Injective base2_0395.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0395_ok : Leaf.okPart base2_0395 [] base2_0395_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0395_chunk0 : Leaf.unkPartM base2_0395_leaf base2_0395_leafM (List.take 32 base2_0395_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0395_chunk1 : Leaf.unkPartM base2_0395_leaf base2_0395_leafM (List.take 32 (List.drop 32 base2_0395_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0395_chunk2 : Leaf.unkPartM base2_0395_leaf base2_0395_leafM (List.take 32 (List.drop 64 base2_0395_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0395_chunk3 : Leaf.unkPartM base2_0395_leaf base2_0395_leafM (List.take 32 (List.drop 96 base2_0395_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0395_rest : Leaf.restPart base2_0395 base2_0395_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0395_checked : Leaf.check base2_0395 [] base2_0395_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0395) (ok := base2_0395_leaf) (chunks := [(List.take 32 base2_0395_U), (List.take 32 (List.drop 32 base2_0395_U)), (List.take 32 (List.drop 64 base2_0395_U)), (List.take 32 (List.drop 96 base2_0395_U))]) base2_0395_ok rfl ?_ base2_0395_leafM_ok ?_ base2_0395_rest
  · rw [base2_0395_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0395_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0395_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0395_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0395_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 396. A private group that is empty is not listed. -/
def base2_0396 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 3}, {2, 4}, {2, 5}, {4, 5}, {0, 1, 3}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0396_nz : NeZero base2_0396.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0396_U : List (Fin base2_0396.n × Fin base2_0396.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (8 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (5 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((8 : Fin 13), (11 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (12 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (8 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base2_0396_unknowns : base2_0396.unknownList = base2_0396_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0396_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 3), 1), (.pos (.paircap 5 6), 1),
    (.pos (.paircap 5 10), 1), (.pos (.paircap 6 9), 1), (.pos (.floor {3} [0, 4]), 1),
    (.pos (.impossibleFloor {0, 1, 3} [0, 1, 2, 4, 7, 8, 12]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 9, 10, 11]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1), (.pos (.pair 1 3 (none : Option (Fin 13))), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.pair 2 3 (none : Option (Fin 13))), 1), (.pos (.nosilent 0 8 2 4), 1),
    (.pos (.sees 3 3 [4, 7, 8, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0396_leafM : List (List ℕ) :=
  [[], [], [], [], [], [17], [], [3689], [], [], [], [], [], [], [], [4496]]

/-- The masks are those of the entries. -/
theorem base2_0396_leafM_ok : base2_0396_leafM = base2_0396_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0396_plainE : base2_0396.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0396_inj : Function.Injective base2_0396.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0396_ok : Leaf.okPart base2_0396 [] base2_0396_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0396_chunk0 : Leaf.unkPartM base2_0396_leaf base2_0396_leafM (List.take 32 base2_0396_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0396_chunk1 : Leaf.unkPartM base2_0396_leaf base2_0396_leafM (List.take 32 (List.drop 32 base2_0396_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0396_chunk2 : Leaf.unkPartM base2_0396_leaf base2_0396_leafM (List.take 32 (List.drop 64 base2_0396_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0396_chunk3 : Leaf.unkPartM base2_0396_leaf base2_0396_leafM (List.take 32 (List.drop 96 base2_0396_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0396_rest : Leaf.restPart base2_0396 base2_0396_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0396_checked : Leaf.check base2_0396 [] base2_0396_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0396) (ok := base2_0396_leaf) (chunks := [(List.take 32 base2_0396_U), (List.take 32 (List.drop 32 base2_0396_U)), (List.take 32 (List.drop 64 base2_0396_U)), (List.take 32 (List.drop 96 base2_0396_U))]) base2_0396_ok rfl ?_ base2_0396_leafM_ok ?_ base2_0396_rest
  · rw [base2_0396_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0396_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0396_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0396_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0396_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 397. A private group that is empty is not listed. -/
def base2_0397 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {2, 3}, {2, 5}, {4, 5}, {0, 1, 3}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 3, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0397_nz : NeZero base2_0397.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0397_U : List (Fin base2_0397.n × Fin base2_0397.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (10 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (9 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (10 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((8 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (6 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (11 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (4 : Fin 13)), ((10 : Fin 13), (5 : Fin 13)), ((10 : Fin 13), (7 : Fin 13)), ((10 : Fin 13), (8 : Fin 13)), ((10 : Fin 13), (12 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (10 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base2_0397_unknowns : base2_0397.unknownList = base2_0397_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0397_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 1), (.pos (.cap 4), 1),
    (.pos (.paircap 5 6), 2), (.pos (.paircap 6 8), 1), (.pos (.floor {2, 3} [0, 3, 4, 9]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 12]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 8, 11]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.nosilent 0 7 1 4), 1), (.pos (.nosilent 0 9 3 4), 1), (.pos (.sees 2 2 [3, 9, 10]), 1),
    (.pos (.sees 4 1 [2, 8, 12]), 1)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0397_leafM : List (List ℕ) :=
  [[], [], [], [], [], [537], [4247], [2405], [2161], [], [], [], [], [], [1544], [4356]]

/-- The masks are those of the entries. -/
theorem base2_0397_leafM_ok : base2_0397_leafM = base2_0397_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0397_plainE : base2_0397.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0397_inj : Function.Injective base2_0397.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0397_ok : Leaf.okPart base2_0397 [] base2_0397_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0397_chunk0 : Leaf.unkPartM base2_0397_leaf base2_0397_leafM (List.take 32 base2_0397_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0397_chunk1 : Leaf.unkPartM base2_0397_leaf base2_0397_leafM (List.take 32 (List.drop 32 base2_0397_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0397_chunk2 : Leaf.unkPartM base2_0397_leaf base2_0397_leafM (List.take 32 (List.drop 64 base2_0397_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0397_chunk3 : Leaf.unkPartM base2_0397_leaf base2_0397_leafM (List.take 32 (List.drop 96 base2_0397_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0397_rest : Leaf.restPart base2_0397 base2_0397_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0397_checked : Leaf.check base2_0397 [] base2_0397_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0397) (ok := base2_0397_leaf) (chunks := [(List.take 32 base2_0397_U), (List.take 32 (List.drop 32 base2_0397_U)), (List.take 32 (List.drop 64 base2_0397_U)), (List.take 32 (List.drop 96 base2_0397_U))]) base2_0397_ok rfl ?_ base2_0397_leafM_ok ?_ base2_0397_rest
  · rw [base2_0397_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0397_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0397_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0397_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0397_chunk3

/-- The labels, the sizes of their classes and the ordered edge total of
representative 398. A private group that is empty is not listed. -/
def base2_0398 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {2, 4}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 3}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0398_nz : NeZero base2_0398.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0398_U : List (Fin base2_0398.n × Fin base2_0398.n) :=
  [((0 : Fin 14), (0 : Fin 14)), ((0 : Fin 14), (1 : Fin 14)), ((0 : Fin 14), (2 : Fin 14)), ((0 : Fin 14), (3 : Fin 14)), ((0 : Fin 14), (4 : Fin 14)), ((0 : Fin 14), (5 : Fin 14)), ((0 : Fin 14), (6 : Fin 14)), ((0 : Fin 14), (7 : Fin 14)), ((0 : Fin 14), (8 : Fin 14)), ((0 : Fin 14), (9 : Fin 14)), ((0 : Fin 14), (10 : Fin 14)), ((0 : Fin 14), (11 : Fin 14)), ((0 : Fin 14), (12 : Fin 14)), ((0 : Fin 14), (13 : Fin 14)), ((1 : Fin 14), (0 : Fin 14)), ((1 : Fin 14), (2 : Fin 14)), ((1 : Fin 14), (3 : Fin 14)), ((1 : Fin 14), (4 : Fin 14)), ((1 : Fin 14), (5 : Fin 14)), ((1 : Fin 14), (6 : Fin 14)), ((1 : Fin 14), (8 : Fin 14)), ((1 : Fin 14), (9 : Fin 14)), ((1 : Fin 14), (10 : Fin 14)), ((1 : Fin 14), (11 : Fin 14)), ((1 : Fin 14), (12 : Fin 14)), ((2 : Fin 14), (0 : Fin 14)), ((2 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14)), ((2 : Fin 14), (4 : Fin 14)), ((2 : Fin 14), (5 : Fin 14)), ((2 : Fin 14), (6 : Fin 14)), ((2 : Fin 14), (7 : Fin 14)), ((2 : Fin 14), (9 : Fin 14)), ((2 : Fin 14), (10 : Fin 14)), ((2 : Fin 14), (11 : Fin 14)), ((2 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (0 : Fin 14)), ((3 : Fin 14), (1 : Fin 14)), ((3 : Fin 14), (2 : Fin 14)), ((3 : Fin 14), (4 : Fin 14)), ((3 : Fin 14), (5 : Fin 14)), ((3 : Fin 14), (6 : Fin 14)), ((3 : Fin 14), (7 : Fin 14)), ((3 : Fin 14), (8 : Fin 14)), ((3 : Fin 14), (11 : Fin 14)), ((3 : Fin 14), (12 : Fin 14)), ((3 : Fin 14), (13 : Fin 14)), ((4 : Fin 14), (0 : Fin 14)), ((4 : Fin 14), (1 : Fin 14)), ((4 : Fin 14), (2 : Fin 14)), ((4 : Fin 14), (3 : Fin 14)), ((4 : Fin 14), (5 : Fin 14)), ((4 : Fin 14), (6 : Fin 14)), ((4 : Fin 14), (8 : Fin 14)), ((4 : Fin 14), (9 : Fin 14)), ((4 : Fin 14), (10 : Fin 14)), ((4 : Fin 14), (12 : Fin 14)), ((5 : Fin 14), (0 : Fin 14)), ((5 : Fin 14), (1 : Fin 14)), ((5 : Fin 14), (2 : Fin 14)), ((5 : Fin 14), (3 : Fin 14)), ((5 : Fin 14), (4 : Fin 14)), ((5 : Fin 14), (6 : Fin 14)), ((5 : Fin 14), (7 : Fin 14)), ((5 : Fin 14), (10 : Fin 14)), ((5 : Fin 14), (11 : Fin 14)), ((5 : Fin 14), (13 : Fin 14)), ((6 : Fin 14), (0 : Fin 14)), ((6 : Fin 14), (1 : Fin 14)), ((6 : Fin 14), (2 : Fin 14)), ((6 : Fin 14), (3 : Fin 14)), ((6 : Fin 14), (4 : Fin 14)), ((6 : Fin 14), (5 : Fin 14)), ((6 : Fin 14), (7 : Fin 14)), ((6 : Fin 14), (8 : Fin 14)), ((6 : Fin 14), (9 : Fin 14)), ((6 : Fin 14), (13 : Fin 14)), ((7 : Fin 14), (0 : Fin 14)), ((7 : Fin 14), (2 : Fin 14)), ((7 : Fin 14), (3 : Fin 14)), ((7 : Fin 14), (5 : Fin 14)), ((7 : Fin 14), (6 : Fin 14)), ((7 : Fin 14), (8 : Fin 14)), ((7 : Fin 14), (9 : Fin 14)), ((7 : Fin 14), (10 : Fin 14)), ((7 : Fin 14), (12 : Fin 14)), ((8 : Fin 14), (0 : Fin 14)), ((8 : Fin 14), (1 : Fin 14)), ((8 : Fin 14), (3 : Fin 14)), ((8 : Fin 14), (4 : Fin 14)), ((8 : Fin 14), (6 : Fin 14)), ((8 : Fin 14), (7 : Fin 14)), ((8 : Fin 14), (10 : Fin 14)), ((8 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (0 : Fin 14)), ((9 : Fin 14), (1 : Fin 14)), ((9 : Fin 14), (2 : Fin 14)), ((9 : Fin 14), (4 : Fin 14)), ((9 : Fin 14), (6 : Fin 14)), ((9 : Fin 14), (7 : Fin 14)), ((9 : Fin 14), (11 : Fin 14)), ((9 : Fin 14), (13 : Fin 14)), ((10 : Fin 14), (0 : Fin 14)), ((10 : Fin 14), (1 : Fin 14)), ((10 : Fin 14), (2 : Fin 14)), ((10 : Fin 14), (4 : Fin 14)), ((10 : Fin 14), (5 : Fin 14)), ((10 : Fin 14), (7 : Fin 14)), ((10 : Fin 14), (8 : Fin 14)), ((10 : Fin 14), (13 : Fin 14)), ((11 : Fin 14), (0 : Fin 14)), ((11 : Fin 14), (1 : Fin 14)), ((11 : Fin 14), (2 : Fin 14)), ((11 : Fin 14), (3 : Fin 14)), ((11 : Fin 14), (5 : Fin 14)), ((11 : Fin 14), (8 : Fin 14)), ((11 : Fin 14), (9 : Fin 14)), ((12 : Fin 14), (0 : Fin 14)), ((12 : Fin 14), (1 : Fin 14)), ((12 : Fin 14), (2 : Fin 14)), ((12 : Fin 14), (3 : Fin 14)), ((12 : Fin 14), (4 : Fin 14)), ((12 : Fin 14), (7 : Fin 14)), ((12 : Fin 14), (13 : Fin 14)), ((13 : Fin 14), (0 : Fin 14)), ((13 : Fin 14), (3 : Fin 14)), ((13 : Fin 14), (5 : Fin 14)), ((13 : Fin 14), (6 : Fin 14)), ((13 : Fin 14), (9 : Fin 14)), ((13 : Fin 14), (10 : Fin 14)), ((13 : Fin 14), (12 : Fin 14))]

theorem base2_0398_unknowns : base2_0398.unknownList = base2_0398_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0398_leaf : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 9), (.pos (.cap 2), 2), (.pos (.cap 3), 2),
    (.pos (.cap 4), 2), (.pos (.cap 5), 2), (.pos (.cap 6), 2),
    (.pos (.floor {0, 2} [0, 1, 3]), 2), (.pos (.floor {1, 2} [0, 2, 3]), 2), (.pos (.floor {2, 5} [0, 3, 6, 10]), 2),
    (.pos (.floor {3, 5} [0, 4, 6, 11]), 2), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 13]), 2), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 9]), 2),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8]), 2), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 9, 10, 12]), 2), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12]), 2),
    (.pos (.contact 0 1), 5), (.pos (.contact 0 2), 3), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 6), 1), (.pos (.nosilent 0 7 1 4), 4), (.pos (.pair 2 6 (none : Option (Fin 14))), 2),
    (.pos (.sees 0 3 [4, 7, 11, 13]), 3), (.pos (.sees 0 4 [5, 8, 9, 12]), 3), (.pos (.sees 0 5 [6, 10, 11, 12]), 2),
    (.pos (.sees 2 5 [6, 10, 11, 12]), 2), (.pos (.sees 3 3 [4, 7, 11, 13]), 2), (.pos (.sees 4 2 [3, 9, 10]), 2),
    (.pos (.sees 5 0 [1, 7, 13]), 2), (.pos (.sees 6 0 [1, 7, 13]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0398_leafM : List (List ℕ) :=
  [[], [], [], [], [], [], [11], [13], [1097], [2129], [8343], [813], [309], [5737], [6257], [], [], [], [], [], [], [10384], [4896], [7232], [7232], [10384], [1544], [8322], [8322]]

/-- The masks are those of the entries. -/
theorem base2_0398_leafM_ok : base2_0398_leafM = base2_0398_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0398_plainE : base2_0398.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0398_inj : Function.Injective base2_0398.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0398_ok : Leaf.okPart base2_0398 [] base2_0398_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0398_chunk0 : Leaf.unkPartM base2_0398_leaf base2_0398_leafM (List.take 32 base2_0398_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0398_chunk1 : Leaf.unkPartM base2_0398_leaf base2_0398_leafM (List.take 32 (List.drop 32 base2_0398_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0398_chunk2 : Leaf.unkPartM base2_0398_leaf base2_0398_leafM (List.take 32 (List.drop 64 base2_0398_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0398_chunk3 : Leaf.unkPartM base2_0398_leaf base2_0398_leafM (List.take 32 (List.drop 96 base2_0398_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 4. -/
theorem base2_0398_chunk4 : Leaf.unkPartM base2_0398_leaf base2_0398_leafM (List.take 32 (List.drop 128 base2_0398_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0398_rest : Leaf.restPart base2_0398 base2_0398_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0398_checked : Leaf.check base2_0398 [] base2_0398_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0398) (ok := base2_0398_leaf) (chunks := [(List.take 32 base2_0398_U), (List.take 32 (List.drop 32 base2_0398_U)), (List.take 32 (List.drop 64 base2_0398_U)), (List.take 32 (List.drop 96 base2_0398_U)), (List.take 32 (List.drop 128 base2_0398_U))]) base2_0398_ok rfl ?_ base2_0398_leafM_ok ?_ base2_0398_rest
  · rw [base2_0398_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0398_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0398_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0398_chunk2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0398_chunk3
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0398_chunk4

/-- The labels, the sizes of their classes and the ordered edge total of
representative 399. A private group that is empty is not listed. -/
def base2_0399 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 3}, {1, 4}, {2, 5}, {3, 4}, {4, 5}, {0, 1, 3}],
   [7, 4, 4, 4, 3, 2, 2, 1, 1, 2, 1, 2, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance base2_0399_nz : NeZero base2_0399.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
def base2_0399_U : List (Fin base2_0399.n × Fin base2_0399.n) :=
  [((0 : Fin 13), (0 : Fin 13)), ((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (2 : Fin 13)), ((0 : Fin 13), (3 : Fin 13)), ((0 : Fin 13), (4 : Fin 13)), ((0 : Fin 13), (5 : Fin 13)), ((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((0 : Fin 13), (8 : Fin 13)), ((0 : Fin 13), (9 : Fin 13)), ((0 : Fin 13), (10 : Fin 13)), ((0 : Fin 13), (11 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (0 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((1 : Fin 13), (3 : Fin 13)), ((1 : Fin 13), (4 : Fin 13)), ((1 : Fin 13), (5 : Fin 13)), ((1 : Fin 13), (6 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((1 : Fin 13), (9 : Fin 13)), ((1 : Fin 13), (10 : Fin 13)), ((1 : Fin 13), (11 : Fin 13)), ((2 : Fin 13), (0 : Fin 13)), ((2 : Fin 13), (1 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((2 : Fin 13), (4 : Fin 13)), ((2 : Fin 13), (5 : Fin 13)), ((2 : Fin 13), (6 : Fin 13)), ((2 : Fin 13), (7 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((2 : Fin 13), (10 : Fin 13)), ((2 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (0 : Fin 13)), ((3 : Fin 13), (1 : Fin 13)), ((3 : Fin 13), (2 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((3 : Fin 13), (5 : Fin 13)), ((3 : Fin 13), (6 : Fin 13)), ((3 : Fin 13), (7 : Fin 13)), ((3 : Fin 13), (8 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((3 : Fin 13), (11 : Fin 13)), ((3 : Fin 13), (12 : Fin 13)), ((4 : Fin 13), (0 : Fin 13)), ((4 : Fin 13), (1 : Fin 13)), ((4 : Fin 13), (2 : Fin 13)), ((4 : Fin 13), (3 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((4 : Fin 13), (6 : Fin 13)), ((4 : Fin 13), (8 : Fin 13)), ((4 : Fin 13), (9 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (0 : Fin 13)), ((5 : Fin 13), (1 : Fin 13)), ((5 : Fin 13), (2 : Fin 13)), ((5 : Fin 13), (3 : Fin 13)), ((5 : Fin 13), (4 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((5 : Fin 13), (7 : Fin 13)), ((5 : Fin 13), (9 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (0 : Fin 13)), ((6 : Fin 13), (1 : Fin 13)), ((6 : Fin 13), (2 : Fin 13)), ((6 : Fin 13), (3 : Fin 13)), ((6 : Fin 13), (4 : Fin 13)), ((6 : Fin 13), (5 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((6 : Fin 13), (8 : Fin 13)), ((6 : Fin 13), (10 : Fin 13)), ((6 : Fin 13), (12 : Fin 13)), ((7 : Fin 13), (0 : Fin 13)), ((7 : Fin 13), (2 : Fin 13)), ((7 : Fin 13), (3 : Fin 13)), ((7 : Fin 13), (5 : Fin 13)), ((7 : Fin 13), (6 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((7 : Fin 13), (9 : Fin 13)), ((7 : Fin 13), (11 : Fin 13)), ((8 : Fin 13), (0 : Fin 13)), ((8 : Fin 13), (1 : Fin 13)), ((8 : Fin 13), (3 : Fin 13)), ((8 : Fin 13), (4 : Fin 13)), ((8 : Fin 13), (6 : Fin 13)), ((8 : Fin 13), (7 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((9 : Fin 13), (0 : Fin 13)), ((9 : Fin 13), (1 : Fin 13)), ((9 : Fin 13), (2 : Fin 13)), ((9 : Fin 13), (4 : Fin 13)), ((9 : Fin 13), (5 : Fin 13)), ((9 : Fin 13), (7 : Fin 13)), ((9 : Fin 13), (8 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((9 : Fin 13), (12 : Fin 13)), ((10 : Fin 13), (0 : Fin 13)), ((10 : Fin 13), (1 : Fin 13)), ((10 : Fin 13), (2 : Fin 13)), ((10 : Fin 13), (3 : Fin 13)), ((10 : Fin 13), (6 : Fin 13)), ((10 : Fin 13), (9 : Fin 13)), ((11 : Fin 13), (0 : Fin 13)), ((11 : Fin 13), (1 : Fin 13)), ((11 : Fin 13), (2 : Fin 13)), ((11 : Fin 13), (3 : Fin 13)), ((11 : Fin 13), (4 : Fin 13)), ((11 : Fin 13), (7 : Fin 13)), ((11 : Fin 13), (12 : Fin 13)), ((12 : Fin 13), (0 : Fin 13)), ((12 : Fin 13), (3 : Fin 13)), ((12 : Fin 13), (5 : Fin 13)), ((12 : Fin 13), (6 : Fin 13)), ((12 : Fin 13), (9 : Fin 13)), ((12 : Fin 13), (11 : Fin 13))]

theorem base2_0399_unknowns : base2_0399.unknownList = base2_0399_U := by
  decide +kernel

/-- The rows and integer multipliers of the leaf. -/
def base2_0399_leaf : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 5), (.pos (.cap 2), 2), (.pos (.cap 4), 2),
    (.pos (.cap 6), 4), (.pos (.floor {2, 5} [0, 3, 6, 9]), 2), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 12]), 2),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9]), 2), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 8, 11]), 2), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11]), 2),
    (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 5), 1), (.pos (.pair 1 6 (none : Option (Fin 13))), 4), (.pos (.pair 4 6 (none : Option (Fin 13))), 2),
    (.pos (.sees 0 3 [4, 7, 10, 12]), 3), (.pos (.sees 0 5 [6, 9, 11]), 1), (.pos (.sees 4 1 [2, 8, 12]), 2),
    (.pos (.sees 4 2 [3, 9]), 2), (.pos (.sees 6 1 [2, 8, 12]), 2), (.pos (.sees 6 3 [4, 7, 10, 12]), 2),
    (.pos (.sees 10 1 [2, 8, 12]), 2)
  ]

/-- The bit masks of the lists of positions of the entries of the leaf. -/
def base2_0399_leafM : List (List ℕ) :=
  [[], [], [], [], [585], [4247], [589], [2405], [3185], [], [], [], [], [], [], [5264], [2624], [4356], [520], [4356], [5264], [4356]]

/-- The masks are those of the entries. -/
theorem base2_0399_leafM_ok : base2_0399_leafM = base2_0399_leaf.map (fun e => e.1.kind.masksN) := by
  decide +kernel

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem base2_0399_plainE : base2_0399.plainE := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem base2_0399_inj : Function.Injective base2_0399.lab := by
  decide +kernel

/-- The entries of the leaf are well formed. -/
theorem base2_0399_ok : Leaf.okPart base2_0399 [] base2_0399_leaf = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 0. -/
theorem base2_0399_chunk0 : Leaf.unkPartM base2_0399_leaf base2_0399_leafM (List.take 32 base2_0399_U) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 1. -/
theorem base2_0399_chunk1 : Leaf.unkPartM base2_0399_leaf base2_0399_leafM (List.take 32 (List.drop 32 base2_0399_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 2. -/
theorem base2_0399_chunk2 : Leaf.unkPartM base2_0399_leaf base2_0399_leafM (List.take 32 (List.drop 64 base2_0399_U)) = true := by
  decide +kernel

/-- The multipliers give nonpositive combined coefficients on chunk 3. -/
theorem base2_0399_chunk3 : Leaf.unkPartM base2_0399_leaf base2_0399_leafM (List.take 32 (List.drop 96 base2_0399_U)) = true := by
  decide +kernel

/-- The multipliers are nonnegative and the combined bound is positive. -/
theorem base2_0399_rest : Leaf.restPart base2_0399 base2_0399_leaf = true := by
  decide +kernel

/-- The kernel has checked the certificate of the leaf. -/
theorem base2_0399_checked : Leaf.check base2_0399 [] base2_0399_leaf = true := by
  refine Leaf.check_ofM (cfg := base2_0399) (ok := base2_0399_leaf) (chunks := [(List.take 32 base2_0399_U), (List.take 32 (List.drop 32 base2_0399_U)), (List.take 32 (List.drop 64 base2_0399_U)), (List.take 32 (List.drop 96 base2_0399_U))]) base2_0399_ok rfl ?_ base2_0399_leafM_ok ?_ base2_0399_rest
  · rw [base2_0399_unknowns]
    decide
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0399_chunk0
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0399_chunk1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact base2_0399_chunk2
    rcases List.mem_singleton.mp hc with rfl
    exact base2_0399_chunk3

end Erdos151
