import MathProofs.Erdos151.RamseyDoubleGraphs

/-! The kernel checks of some pieces of the enumeration of the multigraphs
of double labels over the five pairs of the mark 0. The generator
`double_graphs.py` of the independent check writes this file. -/

open Finset

namespace Erdos151

/-- The permutations of the marks for the piece [1, 0, 0, 0, 0]. -/
def Multi.renames_10000 : Fin 0 → (Fin 6 → Fin 6) :=
  ![]

/-- The representatives for the piece [1, 0, 0, 0, 0]. -/
def Multi.reps_10000 : Fin 0 → Fin 21 :=
  ![]

/-- The piece [1, 0, 0, 0, 0] has 0 multigraphs. -/
theorem Multi.len_10000 : (Multi.piece [1, 0, 0, 0, 0]).length = 0 := by
  decide +kernel

/-- The encodings of the piece [1, 0, 0, 0, 0] are those of the independent check. -/
theorem Multi.enc_10000 : (Multi.piece [1, 0, 0, 0, 0]).map Multi.encode =
    [] := by
  decide +kernel

/-- Every permutation of the piece [1, 0, 0, 0, 0] is fit. -/
theorem Multi.ok_10000 : ∀ j : Fin 0, Multi.Good (Multi.renames_10000 j) := fun j => Fin.elim0 j

/-- The permutation carries the multigraph of the piece [1, 0, 0, 0, 0] to the
multigraph of double labels of its representative. -/
theorem Multi.cov_10000 : ∀ j : Fin 0, ∀ a b : Fin 6,
    (Multi.piece [1, 0, 0, 0, 0]).get (Fin.cast Multi.len_10000.symm j) (Multi.renames_10000 j a) (Multi.renames_10000 j b) =
      Config.mult (silentConfigOf (Multi.reps_10000 j)) a b := fun j => Fin.elim0 j

/-- Every multigraph of the piece [1, 0, 0, 0, 0] is carried to the multigraph of
double labels of a representative. -/
theorem Multi.covered_10000 : ∀ χ ∈ Multi.piece [1, 0, 0, 0, 0],
    ∃ f i, Multi.Good f ∧ ∀ a b : Fin 6, χ (f a) (f b) = Config.mult (silentConfigOf i) a b := by
  intro χ hχ
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hχ
  rw [Multi.len_10000] at hj
  exact absurd hj (Nat.not_lt_zero j)

/-- The permutations of the marks for the piece [1, 0, 0, 0, 1]. -/
def Multi.renames_10001 : Fin 21 → (Fin 6 → Fin 6) :=
  ![
    ![0, 1, 2, 3, 4, 5], ![0, 1, 3, 2, 4, 5], ![0, 1, 4, 2, 3, 5],
    ![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 5], ![0, 1, 3, 2, 4, 5],
    ![0, 1, 2, 3, 4, 5], ![0, 1, 3, 2, 4, 5], ![0, 1, 2, 3, 4, 5],
    ![0, 1, 2, 4, 3, 5], ![0, 1, 2, 4, 3, 5], ![0, 1, 2, 4, 3, 5],
    ![0, 1, 2, 4, 3, 5], ![0, 1, 4, 2, 3, 5], ![0, 1, 4, 2, 3, 5],
    ![0, 1, 3, 4, 2, 5], ![0, 1, 3, 4, 2, 5], ![0, 1, 3, 4, 2, 5],
    ![0, 1, 4, 3, 2, 5], ![0, 1, 3, 4, 2, 5], ![0, 1, 4, 3, 2, 5]
  ]

/-- The representatives for the piece [1, 0, 0, 0, 1]. -/
def Multi.reps_10001 : Fin 21 → Fin 21 :=
  ![
    0, 0, 0, 4, 3, 4, 1, 1, 2, 4, 1, 2, 3, 1, 4, 2, 1, 4, 1, 3, 4
  ]

/-- The piece [1, 0, 0, 0, 1] has 21 multigraphs. -/
theorem Multi.len_10001 : (Multi.piece [1, 0, 0, 0, 1]).length = 21 := by
  decide +kernel

/-- The encodings of the piece [1, 0, 0, 0, 1] are those of the independent check. -/
theorem Multi.enc_10001 : (Multi.piece [1, 0, 0, 0, 1]).map Multi.encode =
    [
    39125249, 86311169, 286851329, 42221825, 89407745, 136593665, 289947905, 337133825, 537673985, 42995969, 90181889, 137367809, 290722049,
    337907969, 538448129, 58721537, 105907457, 153093377, 306447617, 353633537, 554173697
  ] := by
  decide +kernel

/-- Every permutation of the piece [1, 0, 0, 0, 1] is fit. -/
theorem Multi.ok_10001 : ∀ j : Fin 21, Multi.Good (Multi.renames_10001 j) := by
  decide +kernel

/-- The permutation carries the multigraph of the piece [1, 0, 0, 0, 1] to the
multigraph of double labels of its representative. -/
theorem Multi.cov_10001 : ∀ j : Fin 21, ∀ a b : Fin 6,
    (Multi.piece [1, 0, 0, 0, 1]).get (Fin.cast Multi.len_10001.symm j) (Multi.renames_10001 j a) (Multi.renames_10001 j b) =
      Config.mult (silentConfigOf (Multi.reps_10001 j)) a b := by
  decide +kernel

/-- Every multigraph of the piece [1, 0, 0, 0, 1] is carried to the multigraph of
double labels of a representative. -/
theorem Multi.covered_10001 : ∀ χ ∈ Multi.piece [1, 0, 0, 0, 1],
    ∃ f i, Multi.Good f ∧ ∀ a b : Fin 6, χ (f a) (f b) = Config.mult (silentConfigOf i) a b := by
  intro χ hχ
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hχ
  rw [Multi.len_10001] at hj
  refine ⟨Multi.renames_10001 ⟨j, hj⟩, Multi.reps_10001 ⟨j, hj⟩, Multi.ok_10001 _, fun a b => ?_⟩
  rw [← he]
  exact Multi.cov_10001 ⟨j, hj⟩ a b

/-- The permutations of the marks for the piece [1, 0, 0, 1, 0]. -/
def Multi.renames_10010 : Fin 21 → (Fin 6 → Fin 6) :=
  ![
    ![0, 1, 3, 2, 5, 4], ![0, 1, 2, 3, 5, 4], ![0, 1, 2, 3, 5, 4],
    ![0, 1, 3, 2, 5, 4], ![0, 1, 2, 3, 5, 4], ![0, 1, 2, 3, 5, 4],
    ![0, 1, 3, 2, 5, 4], ![0, 1, 2, 3, 5, 4], ![0, 1, 5, 2, 3, 4],
    ![0, 1, 2, 5, 3, 4], ![0, 1, 2, 5, 3, 4], ![0, 1, 2, 5, 3, 4],
    ![0, 1, 5, 2, 3, 4], ![0, 1, 2, 5, 3, 4], ![0, 1, 5, 2, 3, 4],
    ![0, 1, 3, 5, 2, 4], ![0, 1, 3, 5, 2, 4], ![0, 1, 3, 5, 2, 4],
    ![0, 1, 3, 5, 2, 4], ![0, 1, 5, 3, 2, 4], ![0, 1, 5, 3, 2, 4]
  ]

/-- The representatives for the piece [1, 0, 0, 1, 0]. -/
def Multi.reps_10010 : Fin 21 → Fin 21 :=
  ![
    4, 3, 4, 1, 1, 2, 0, 0, 0, 2, 1, 4, 1, 3, 4, 4, 1, 2, 3, 1, 4
  ]

/-- The piece [1, 0, 0, 1, 0] has 21 multigraphs. -/
theorem Multi.len_10010 : (Multi.piece [1, 0, 0, 1, 0]).length = 21 := by
  decide +kernel

/-- The encodings of the piece [1, 0, 0, 1, 0] are those of the independent check. -/
theorem Multi.enc_10010 : (Multi.piece [1, 0, 0, 1, 0]).map Multi.encode =
    [
    42270785, 89456705, 136642625, 289996865, 337182785, 537722945, 92553281, 139739201, 340279361, 46141505, 93327425, 140513345, 293867585,
    341053505, 541593665, 109052993, 156238913, 203424833, 356779073, 403964993, 604505153
  ] := by
  decide +kernel

/-- Every permutation of the piece [1, 0, 0, 1, 0] is fit. -/
theorem Multi.ok_10010 : ∀ j : Fin 21, Multi.Good (Multi.renames_10010 j) := by
  decide +kernel

/-- The permutation carries the multigraph of the piece [1, 0, 0, 1, 0] to the
multigraph of double labels of its representative. -/
theorem Multi.cov_10010 : ∀ j : Fin 21, ∀ a b : Fin 6,
    (Multi.piece [1, 0, 0, 1, 0]).get (Fin.cast Multi.len_10010.symm j) (Multi.renames_10010 j a) (Multi.renames_10010 j b) =
      Config.mult (silentConfigOf (Multi.reps_10010 j)) a b := by
  decide +kernel

/-- Every multigraph of the piece [1, 0, 0, 1, 0] is carried to the multigraph of
double labels of a representative. -/
theorem Multi.covered_10010 : ∀ χ ∈ Multi.piece [1, 0, 0, 1, 0],
    ∃ f i, Multi.Good f ∧ ∀ a b : Fin 6, χ (f a) (f b) = Config.mult (silentConfigOf i) a b := by
  intro χ hχ
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hχ
  rw [Multi.len_10010] at hj
  refine ⟨Multi.renames_10010 ⟨j, hj⟩, Multi.reps_10010 ⟨j, hj⟩, Multi.ok_10010 _, fun a b => ?_⟩
  rw [← he]
  exact Multi.cov_10010 ⟨j, hj⟩ a b

end Erdos151
