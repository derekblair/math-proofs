import MathProofs.Erdos151.RamseyDoubleGraphs

/-! The kernel checks of some pieces of the enumeration of the multigraphs
of double labels over the five pairs of the mark 0. The generator
`double_graphs.py` of the independent check writes this file. -/

open Finset

namespace Erdos151

/-- The permutations of the marks for the piece [0, 0, 0, 1, 0]. -/
def Multi.renames_00010 : Fin 0 → (Fin 6 → Fin 6) :=
  ![]

/-- The representatives for the piece [0, 0, 0, 1, 0]. -/
def Multi.reps_00010 : Fin 0 → Fin 21 :=
  ![]

/-- The piece [0, 0, 0, 1, 0] has 0 multigraphs. -/
theorem Multi.len_00010 : (Multi.piece [0, 0, 0, 1, 0]).length = 0 := by
  decide +kernel

/-- The encodings of the piece [0, 0, 0, 1, 0] are those of the independent check. -/
theorem Multi.enc_00010 : (Multi.piece [0, 0, 0, 1, 0]).map Multi.encode =
    [] := by
  decide +kernel

/-- Every permutation of the piece [0, 0, 0, 1, 0] is fit. -/
theorem Multi.ok_00010 : ∀ j : Fin 0, Multi.Good (Multi.renames_00010 j) := fun j => Fin.elim0 j

/-- The permutation carries the multigraph of the piece [0, 0, 0, 1, 0] to the
multigraph of double labels of its representative. -/
theorem Multi.cov_00010 : ∀ j : Fin 0, ∀ a b : Fin 6,
    (Multi.piece [0, 0, 0, 1, 0]).get (Fin.cast Multi.len_00010.symm j) (Multi.renames_00010 j a) (Multi.renames_00010 j b) =
      Config.mult (silentConfigOf (Multi.reps_00010 j)) a b := fun j => Fin.elim0 j

/-- Every multigraph of the piece [0, 0, 0, 1, 0] is carried to the multigraph of
double labels of a representative. -/
theorem Multi.covered_00010 : ∀ χ ∈ Multi.piece [0, 0, 0, 1, 0],
    ∃ f i, Multi.Good f ∧ ∀ a b : Fin 6, χ (f a) (f b) = Config.mult (silentConfigOf i) a b := by
  intro χ hχ
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hχ
  rw [Multi.len_00010] at hj
  exact absurd hj (Nat.not_lt_zero j)

/-- The permutations of the marks for the piece [0, 0, 0, 1, 1]. -/
def Multi.renames_00011 : Fin 29 → (Fin 6 → Fin 6) :=
  ![
    ![1, 0, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 4],
    ![0, 1, 2, 3, 4, 5], ![1, 0, 2, 3, 5, 4], ![0, 1, 2, 3, 4, 5],
    ![0, 1, 2, 3, 4, 5], ![1, 0, 2, 4, 3, 5], ![0, 1, 2, 3, 5, 4],
    ![0, 1, 2, 3, 5, 4], ![1, 0, 2, 5, 3, 4], ![1, 0, 2, 4, 5, 3],
    ![1, 0, 2, 5, 4, 3], ![1, 0, 2, 4, 5, 3], ![0, 1, 3, 2, 4, 5],
    ![0, 1, 3, 2, 4, 5], ![1, 0, 3, 4, 2, 5], ![0, 1, 3, 2, 5, 4],
    ![0, 1, 3, 2, 5, 4], ![1, 0, 3, 5, 2, 4], ![0, 1, 2, 3, 4, 5],
    ![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 4], ![0, 1, 2, 3, 4, 5],
    ![0, 1, 2, 3, 5, 4], ![0, 1, 2, 3, 4, 5], ![1, 0, 3, 5, 4, 2],
    ![1, 0, 3, 4, 5, 2], ![1, 0, 3, 4, 5, 2]
  ]

/-- The representatives for the piece [0, 0, 0, 1, 1]. -/
def Multi.reps_00011 : Fin 29 → Fin 21 :=
  ![
    12, 9, 9, 8, 12, 11, 10, 10, 10, 11, 10, 18, 18, 17, 10, 11, 10, 11, 10, 10, 16,
    15, 16, 13, 13, 14, 18, 18, 17
  ]

/-- The piece [0, 0, 0, 1, 1] has 29 multigraphs. -/
theorem Multi.len_00011 : (Multi.piece [0, 0, 0, 1, 1]).length = 29 := by
  decide +kernel

/-- The encodings of the piece [0, 0, 0, 1, 1] are those of the independent check. -/
theorem Multi.enc_00011 : (Multi.piece [0, 0, 0, 1, 1]).map Multi.encode =
    [
    18481472, 21578048, 68763968, 269304128, 71860544, 22352192, 69538112, 270078272, 25448768, 72634688, 273174848, 26222912, 73408832,
    273948992, 38077760, 85263680, 285803840, 88360256, 135546176, 336086336, 41948480, 89134400, 136320320, 289674560, 336860480, 537400640,
    104859968, 152045888, 352586048
  ] := by
  decide +kernel

/-- Every permutation of the piece [0, 0, 0, 1, 1] is fit. -/
theorem Multi.ok_00011 : ∀ j : Fin 29, Multi.Good (Multi.renames_00011 j) := by
  decide +kernel

/-- The permutation carries the multigraph of the piece [0, 0, 0, 1, 1] to the
multigraph of double labels of its representative. -/
theorem Multi.cov_00011 : ∀ j : Fin 29, ∀ a b : Fin 6,
    (Multi.piece [0, 0, 0, 1, 1]).get (Fin.cast Multi.len_00011.symm j) (Multi.renames_00011 j a) (Multi.renames_00011 j b) =
      Config.mult (silentConfigOf (Multi.reps_00011 j)) a b := by
  decide +kernel

/-- Every multigraph of the piece [0, 0, 0, 1, 1] is carried to the multigraph of
double labels of a representative. -/
theorem Multi.covered_00011 : ∀ χ ∈ Multi.piece [0, 0, 0, 1, 1],
    ∃ f i, Multi.Good f ∧ ∀ a b : Fin 6, χ (f a) (f b) = Config.mult (silentConfigOf i) a b := by
  intro χ hχ
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hχ
  rw [Multi.len_00011] at hj
  refine ⟨Multi.renames_00011 ⟨j, hj⟩, Multi.reps_00011 ⟨j, hj⟩, Multi.ok_00011 _, fun a b => ?_⟩
  rw [← he]
  exact Multi.cov_00011 ⟨j, hj⟩ a b

/-- The permutations of the marks for the piece [0, 0, 0, 2, 0]. -/
def Multi.renames_00020 : Fin 21 → (Fin 6 → Fin 6) :=
  ![
    ![0, 1, 3, 2, 5, 4], ![0, 1, 2, 3, 5, 4], ![0, 1, 2, 3, 5, 4],
    ![0, 1, 2, 3, 5, 4], ![0, 1, 2, 3, 5, 4], ![0, 1, 2, 3, 5, 4],
    ![0, 1, 2, 5, 3, 4], ![0, 1, 2, 5, 3, 4], ![0, 1, 2, 5, 3, 4],
    ![0, 1, 2, 5, 3, 4], ![0, 1, 5, 2, 3, 4], ![0, 1, 3, 2, 5, 4],
    ![0, 1, 3, 2, 5, 4], ![0, 1, 3, 5, 2, 4], ![0, 1, 3, 5, 2, 4],
    ![0, 1, 5, 3, 2, 4], ![0, 1, 5, 2, 3, 4], ![0, 1, 5, 2, 3, 4],
    ![0, 1, 3, 5, 2, 4], ![0, 1, 3, 5, 2, 4], ![0, 1, 5, 3, 2, 4]
  ]

/-- The representatives for the piece [0, 0, 0, 2, 0]. -/
def Multi.reps_00020 : Fin 21 → Fin 21 :=
  ![
    20, 20, 19, 12, 18, 17, 18, 12, 19, 20, 20, 17, 18, 18, 12, 18, 18, 17, 20, 19, 20
  ]

/-- The piece [0, 0, 0, 2, 0] has 21 multigraphs. -/
theorem Multi.len_00020 : (Multi.piece [0, 0, 0, 2, 0]).length = 21 := by
  decide +kernel

/-- The encodings of the piece [0, 0, 0, 2, 0] are those of the independent check. -/
theorem Multi.enc_00020 : (Multi.piece [0, 0, 0, 2, 0]).map Multi.encode =
    [
    21627008, 68812928, 269353088, 71909504, 25497728, 72683648, 273223808, 75780224, 29368448, 76554368, 277094528, 88409216, 135595136,
    336135296, 138691712, 92279936, 139465856, 340006016, 155191424, 202377344, 402917504
  ] := by
  decide +kernel

/-- Every permutation of the piece [0, 0, 0, 2, 0] is fit. -/
theorem Multi.ok_00020 : ∀ j : Fin 21, Multi.Good (Multi.renames_00020 j) := by
  decide +kernel

/-- The permutation carries the multigraph of the piece [0, 0, 0, 2, 0] to the
multigraph of double labels of its representative. -/
theorem Multi.cov_00020 : ∀ j : Fin 21, ∀ a b : Fin 6,
    (Multi.piece [0, 0, 0, 2, 0]).get (Fin.cast Multi.len_00020.symm j) (Multi.renames_00020 j a) (Multi.renames_00020 j b) =
      Config.mult (silentConfigOf (Multi.reps_00020 j)) a b := by
  decide +kernel

/-- Every multigraph of the piece [0, 0, 0, 2, 0] is carried to the multigraph of
double labels of a representative. -/
theorem Multi.covered_00020 : ∀ χ ∈ Multi.piece [0, 0, 0, 2, 0],
    ∃ f i, Multi.Good f ∧ ∀ a b : Fin 6, χ (f a) (f b) = Config.mult (silentConfigOf i) a b := by
  intro χ hχ
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hχ
  rw [Multi.len_00020] at hj
  refine ⟨Multi.renames_00020 ⟨j, hj⟩, Multi.reps_00020 ⟨j, hj⟩, Multi.ok_00020 _, fun a b => ?_⟩
  rw [← he]
  exact Multi.cov_00020 ⟨j, hj⟩ a b

end Erdos151
