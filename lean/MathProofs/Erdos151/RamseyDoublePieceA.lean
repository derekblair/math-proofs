import MathProofs.Erdos151.RamseyDoubleGraphs

/-! The kernel checks of some pieces of the enumeration of the multigraphs
of double labels over the five pairs of the mark 0. The generator
`double_graphs.py` of the independent check writes this file. -/

open Finset

namespace Erdos151

/-- The permutations of the marks for the piece [0, 0, 0, 0, 0]. -/
def Multi.renames_00000 : Fin 0 → (Fin 6 → Fin 6) :=
  ![]

/-- The representatives for the piece [0, 0, 0, 0, 0]. -/
def Multi.reps_00000 : Fin 0 → Fin 21 :=
  ![]

/-- The piece [0, 0, 0, 0, 0] has 0 multigraphs. -/
theorem Multi.len_00000 : (Multi.piece [0, 0, 0, 0, 0]).length = 0 := by
  decide +kernel

/-- The encodings of the piece [0, 0, 0, 0, 0] are those of the independent check. -/
theorem Multi.enc_00000 : (Multi.piece [0, 0, 0, 0, 0]).map Multi.encode =
    [] := by
  decide +kernel

/-- Every permutation of the piece [0, 0, 0, 0, 0] is fit. -/
theorem Multi.ok_00000 : ∀ j : Fin 0, Multi.Good (Multi.renames_00000 j) := fun j => Fin.elim0 j

/-- The permutation carries the multigraph of the piece [0, 0, 0, 0, 0] to the
multigraph of double labels of its representative. -/
theorem Multi.cov_00000 : ∀ j : Fin 0, ∀ a b : Fin 6,
    (Multi.piece [0, 0, 0, 0, 0]).get (Fin.cast Multi.len_00000.symm j) (Multi.renames_00000 j a) (Multi.renames_00000 j b) =
      Config.mult (silentConfigOf (Multi.reps_00000 j)) a b := fun j => Fin.elim0 j

/-- Every multigraph of the piece [0, 0, 0, 0, 0] is carried to the multigraph of
double labels of a representative. -/
theorem Multi.covered_00000 : ∀ χ ∈ Multi.piece [0, 0, 0, 0, 0],
    ∃ f i, Multi.Good f ∧ ∀ a b : Fin 6, χ (f a) (f b) = Config.mult (silentConfigOf i) a b := by
  intro χ hχ
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hχ
  rw [Multi.len_00000] at hj
  exact absurd hj (Nat.not_lt_zero j)

/-- The permutations of the marks for the piece [0, 0, 0, 0, 1]. -/
def Multi.renames_00001 : Fin 0 → (Fin 6 → Fin 6) :=
  ![]

/-- The representatives for the piece [0, 0, 0, 0, 1]. -/
def Multi.reps_00001 : Fin 0 → Fin 21 :=
  ![]

/-- The piece [0, 0, 0, 0, 1] has 0 multigraphs. -/
theorem Multi.len_00001 : (Multi.piece [0, 0, 0, 0, 1]).length = 0 := by
  decide +kernel

/-- The encodings of the piece [0, 0, 0, 0, 1] are those of the independent check. -/
theorem Multi.enc_00001 : (Multi.piece [0, 0, 0, 0, 1]).map Multi.encode =
    [] := by
  decide +kernel

/-- Every permutation of the piece [0, 0, 0, 0, 1] is fit. -/
theorem Multi.ok_00001 : ∀ j : Fin 0, Multi.Good (Multi.renames_00001 j) := fun j => Fin.elim0 j

/-- The permutation carries the multigraph of the piece [0, 0, 0, 0, 1] to the
multigraph of double labels of its representative. -/
theorem Multi.cov_00001 : ∀ j : Fin 0, ∀ a b : Fin 6,
    (Multi.piece [0, 0, 0, 0, 1]).get (Fin.cast Multi.len_00001.symm j) (Multi.renames_00001 j a) (Multi.renames_00001 j b) =
      Config.mult (silentConfigOf (Multi.reps_00001 j)) a b := fun j => Fin.elim0 j

/-- Every multigraph of the piece [0, 0, 0, 0, 1] is carried to the multigraph of
double labels of a representative. -/
theorem Multi.covered_00001 : ∀ χ ∈ Multi.piece [0, 0, 0, 0, 1],
    ∃ f i, Multi.Good f ∧ ∀ a b : Fin 6, χ (f a) (f b) = Config.mult (silentConfigOf i) a b := by
  intro χ hχ
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hχ
  rw [Multi.len_00001] at hj
  exact absurd hj (Nat.not_lt_zero j)

/-- The permutations of the marks for the piece [0, 0, 0, 0, 2]. -/
def Multi.renames_00002 : Fin 21 → (Fin 6 → Fin 6) :=
  ![
    ![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 5], ![0, 1, 3, 2, 4, 5],
    ![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 3, 5], ![0, 1, 2, 3, 4, 5],
    ![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 3, 5], ![0, 1, 2, 4, 3, 5],
    ![0, 1, 2, 4, 3, 5], ![0, 1, 4, 2, 3, 5], ![0, 1, 3, 4, 2, 5],
    ![0, 1, 3, 2, 4, 5], ![0, 1, 3, 2, 4, 5], ![0, 1, 3, 4, 2, 5],
    ![0, 1, 4, 2, 3, 5], ![0, 1, 4, 3, 2, 5], ![0, 1, 4, 2, 3, 5],
    ![0, 1, 3, 4, 2, 5], ![0, 1, 3, 4, 2, 5], ![0, 1, 4, 3, 2, 5]
  ]

/-- The representatives for the piece [0, 0, 0, 0, 2]. -/
def Multi.reps_00002 : Fin 21 → Fin 21 :=
  ![
    12, 20, 20, 19, 12, 17, 18, 18, 20, 19, 20, 12, 18, 17, 18, 18, 18, 17, 19, 20, 20
  ]

/-- The piece [0, 0, 0, 0, 2] has 21 multigraphs. -/
theorem Multi.len_00002 : (Multi.piece [0, 0, 0, 0, 2]).length = 21 := by
  decide +kernel

/-- The encodings of the piece [0, 0, 0, 0, 2] are those of the independent check. -/
theorem Multi.enc_00002 : (Multi.piece [0, 0, 0, 0, 2]).map Multi.encode =
    [
    18432512, 21529088, 68715008, 269255168, 19206656, 22303232, 69489152, 270029312, 23077376, 70263296, 270803456, 34932224, 38028800,
    85214720, 285754880, 38802944, 85988864, 286529024, 54528512, 101714432, 302254592
  ] := by
  decide +kernel

/-- Every permutation of the piece [0, 0, 0, 0, 2] is fit. -/
theorem Multi.ok_00002 : ∀ j : Fin 21, Multi.Good (Multi.renames_00002 j) := by
  decide +kernel

/-- The permutation carries the multigraph of the piece [0, 0, 0, 0, 2] to the
multigraph of double labels of its representative. -/
theorem Multi.cov_00002 : ∀ j : Fin 21, ∀ a b : Fin 6,
    (Multi.piece [0, 0, 0, 0, 2]).get (Fin.cast Multi.len_00002.symm j) (Multi.renames_00002 j a) (Multi.renames_00002 j b) =
      Config.mult (silentConfigOf (Multi.reps_00002 j)) a b := by
  decide +kernel

/-- Every multigraph of the piece [0, 0, 0, 0, 2] is carried to the multigraph of
double labels of a representative. -/
theorem Multi.covered_00002 : ∀ χ ∈ Multi.piece [0, 0, 0, 0, 2],
    ∃ f i, Multi.Good f ∧ ∀ a b : Fin 6, χ (f a) (f b) = Config.mult (silentConfigOf i) a b := by
  intro χ hχ
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hχ
  rw [Multi.len_00002] at hj
  refine ⟨Multi.renames_00002 ⟨j, hj⟩, Multi.reps_00002 ⟨j, hj⟩, Multi.ok_00002 _, fun a b => ?_⟩
  rw [← he]
  exact Multi.cov_00002 ⟨j, hj⟩ a b

end Erdos151
