import MathProofs.Erdos151.RamseyDoubleGraphs

/-! The kernel checks of some pieces of the enumeration of the multigraphs
of double labels over the five pairs of the mark 0. The generator
`double_graphs.py` of the independent check writes this file. -/

open Finset

namespace Erdos151

/-- The permutations of the marks for the piece [0, 0, 2, 0, 0]. -/
def Multi.renames_00200 : Fin 21 → (Fin 6 → Fin 6) :=
  ![
    ![0, 1, 4, 2, 5, 3], ![0, 1, 2, 4, 5, 3], ![0, 1, 2, 4, 5, 3],
    ![0, 1, 2, 4, 5, 3], ![0, 1, 2, 5, 4, 3], ![0, 1, 2, 4, 5, 3],
    ![0, 1, 2, 5, 4, 3], ![0, 1, 5, 2, 4, 3], ![0, 1, 2, 5, 4, 3],
    ![0, 1, 2, 4, 5, 3], ![0, 1, 2, 5, 4, 3], ![0, 1, 4, 2, 5, 3],
    ![0, 1, 4, 5, 2, 3], ![0, 1, 4, 2, 5, 3], ![0, 1, 5, 4, 2, 3],
    ![0, 1, 5, 2, 4, 3], ![0, 1, 5, 2, 4, 3], ![0, 1, 4, 5, 2, 3],
    ![0, 1, 4, 5, 2, 3], ![0, 1, 5, 4, 2, 3], ![0, 1, 4, 5, 2, 3]
  ]

/-- The representatives for the piece [0, 0, 2, 0, 0]. -/
def Multi.reps_00200 : Fin 21 → Fin 21 :=
  ![
    20, 19, 20, 18, 18, 17, 19, 20, 20, 12, 12, 17, 18, 18, 18, 17, 18, 12, 20, 20, 19
  ]

/-- The piece [0, 0, 2, 0, 0] has 21 multigraphs. -/
theorem Multi.len_00200 : (Multi.piece [0, 0, 2, 0, 0]).length = 21 := by
  decide +kernel

/-- The encodings of the piece [0, 0, 2, 0, 0] are those of the independent check. -/
theorem Multi.enc_00200 : (Multi.piece [0, 0, 2, 0, 0]).map Multi.encode =
    [
    23199776, 70385696, 270925856, 26296352, 73482272, 274022432, 29392928, 76578848, 277119008, 274796576, 277893152, 290522144, 337708064,
    538248224, 293618720, 340804640, 541344800, 542118944, 557844512, 605030432, 805570592
  ] := by
  decide +kernel

/-- Every permutation of the piece [0, 0, 2, 0, 0] is fit. -/
theorem Multi.ok_00200 : ∀ j : Fin 21, Multi.Good (Multi.renames_00200 j) := by
  decide +kernel

/-- The permutation carries the multigraph of the piece [0, 0, 2, 0, 0] to the
multigraph of double labels of its representative. -/
theorem Multi.cov_00200 : ∀ j : Fin 21, ∀ a b : Fin 6,
    (Multi.piece [0, 0, 2, 0, 0]).get (Fin.cast Multi.len_00200.symm j) (Multi.renames_00200 j a) (Multi.renames_00200 j b) =
      Config.mult (silentConfigOf (Multi.reps_00200 j)) a b := by
  decide +kernel

/-- Every multigraph of the piece [0, 0, 2, 0, 0] is carried to the multigraph of
double labels of a representative. -/
theorem Multi.covered_00200 : ∀ χ ∈ Multi.piece [0, 0, 2, 0, 0],
    ∃ f i, Multi.Good f ∧ ∀ a b : Fin 6, χ (f a) (f b) = Config.mult (silentConfigOf i) a b := by
  intro χ hχ
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hχ
  rw [Multi.len_00200] at hj
  refine ⟨Multi.renames_00200 ⟨j, hj⟩, Multi.reps_00200 ⟨j, hj⟩, Multi.ok_00200 _, fun a b => ?_⟩
  rw [← he]
  exact Multi.cov_00200 ⟨j, hj⟩ a b

/-- The permutations of the marks for the piece [0, 1, 0, 0, 0]. -/
def Multi.renames_01000 : Fin 0 → (Fin 6 → Fin 6) :=
  ![]

/-- The representatives for the piece [0, 1, 0, 0, 0]. -/
def Multi.reps_01000 : Fin 0 → Fin 21 :=
  ![]

/-- The piece [0, 1, 0, 0, 0] has 0 multigraphs. -/
theorem Multi.len_01000 : (Multi.piece [0, 1, 0, 0, 0]).length = 0 := by
  decide +kernel

/-- The encodings of the piece [0, 1, 0, 0, 0] are those of the independent check. -/
theorem Multi.enc_01000 : (Multi.piece [0, 1, 0, 0, 0]).map Multi.encode =
    [] := by
  decide +kernel

/-- Every permutation of the piece [0, 1, 0, 0, 0] is fit. -/
theorem Multi.ok_01000 : ∀ j : Fin 0, Multi.Good (Multi.renames_01000 j) := fun j => Fin.elim0 j

/-- The permutation carries the multigraph of the piece [0, 1, 0, 0, 0] to the
multigraph of double labels of its representative. -/
theorem Multi.cov_01000 : ∀ j : Fin 0, ∀ a b : Fin 6,
    (Multi.piece [0, 1, 0, 0, 0]).get (Fin.cast Multi.len_01000.symm j) (Multi.renames_01000 j a) (Multi.renames_01000 j b) =
      Config.mult (silentConfigOf (Multi.reps_01000 j)) a b := fun j => Fin.elim0 j

/-- Every multigraph of the piece [0, 1, 0, 0, 0] is carried to the multigraph of
double labels of a representative. -/
theorem Multi.covered_01000 : ∀ χ ∈ Multi.piece [0, 1, 0, 0, 0],
    ∃ f i, Multi.Good f ∧ ∀ a b : Fin 6, χ (f a) (f b) = Config.mult (silentConfigOf i) a b := by
  intro χ hχ
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hχ
  rw [Multi.len_01000] at hj
  exact absurd hj (Nat.not_lt_zero j)

/-- The permutations of the marks for the piece [0, 1, 0, 0, 1]. -/
def Multi.renames_01001 : Fin 29 → (Fin 6 → Fin 6) :=
  ![
    ![1, 0, 3, 4, 2, 5], ![1, 0, 3, 2, 4, 5], ![0, 1, 3, 4, 2, 5],
    ![0, 1, 3, 4, 2, 5], ![1, 0, 3, 2, 5, 4], ![1, 0, 3, 2, 5, 4],
    ![1, 0, 3, 5, 2, 4], ![1, 0, 4, 2, 3, 5], ![0, 1, 4, 3, 2, 5],
    ![0, 1, 4, 3, 2, 5], ![0, 1, 3, 4, 2, 5], ![0, 1, 3, 4, 2, 5],
    ![0, 1, 3, 4, 2, 5], ![0, 1, 3, 4, 5, 2], ![0, 1, 3, 4, 2, 5],
    ![0, 1, 3, 4, 5, 2], ![1, 0, 4, 2, 5, 3], ![1, 0, 4, 5, 2, 3],
    ![1, 0, 4, 2, 5, 3], ![0, 1, 3, 4, 2, 5], ![0, 1, 3, 4, 2, 5],
    ![0, 1, 3, 4, 5, 2], ![1, 0, 3, 5, 4, 2], ![0, 1, 3, 4, 5, 2],
    ![0, 1, 3, 4, 5, 2], ![1, 0, 4, 5, 3, 2], ![0, 1, 4, 3, 5, 2],
    ![0, 1, 4, 3, 5, 2], ![1, 0, 3, 4, 5, 2]
  ]

/-- The representatives for the piece [0, 1, 0, 0, 1]. -/
def Multi.reps_01001 : Fin 29 → Fin 21 :=
  ![
    12, 10, 11, 10, 17, 18, 18, 10, 10, 11, 14, 13, 16, 13, 15, 16, 17, 18, 18, 8, 9,
    9, 10, 10, 11, 10, 11, 10, 12
  ]

/-- The piece [0, 1, 0, 0, 1] has 29 multigraphs. -/
theorem Multi.len_01001 : (Multi.piece [0, 1, 0, 0, 1]).length = 29 := by
  decide +kernel

/-- The encodings of the piece [0, 1, 0, 0, 1] are those of the independent check. -/
theorem Multi.enc_01001 : (Multi.piece [0, 1, 0, 0, 1]).map Multi.encode =
    [
    34996484, 38093060, 85278980, 285819140, 88375556, 135561476, 336101636, 38867204, 86053124, 286593284, 41963780, 89149700, 136335620,
    289689860, 336875780, 537415940, 290464004, 337649924, 538190084, 54592772, 101778692, 302318852, 104875268, 152061188, 352601348, 306189572,
    353375492, 553915652, 369101060
  ] := by
  decide +kernel

/-- Every permutation of the piece [0, 1, 0, 0, 1] is fit. -/
theorem Multi.ok_01001 : ∀ j : Fin 29, Multi.Good (Multi.renames_01001 j) := by
  decide +kernel

/-- The permutation carries the multigraph of the piece [0, 1, 0, 0, 1] to the
multigraph of double labels of its representative. -/
theorem Multi.cov_01001 : ∀ j : Fin 29, ∀ a b : Fin 6,
    (Multi.piece [0, 1, 0, 0, 1]).get (Fin.cast Multi.len_01001.symm j) (Multi.renames_01001 j a) (Multi.renames_01001 j b) =
      Config.mult (silentConfigOf (Multi.reps_01001 j)) a b := by
  decide +kernel

/-- Every multigraph of the piece [0, 1, 0, 0, 1] is carried to the multigraph of
double labels of a representative. -/
theorem Multi.covered_01001 : ∀ χ ∈ Multi.piece [0, 1, 0, 0, 1],
    ∃ f i, Multi.Good f ∧ ∀ a b : Fin 6, χ (f a) (f b) = Config.mult (silentConfigOf i) a b := by
  intro χ hχ
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hχ
  rw [Multi.len_01001] at hj
  refine ⟨Multi.renames_01001 ⟨j, hj⟩, Multi.reps_01001 ⟨j, hj⟩, Multi.ok_01001 _, fun a b => ?_⟩
  rw [← he]
  exact Multi.cov_01001 ⟨j, hj⟩ a b

end Erdos151
