import MathProofs.Erdos151.RamseyDoubleGraphs

/-! The kernel checks of some pieces of the enumeration of the multigraphs
of double labels over the five pairs of the mark 0. The generator
`double_graphs.py` of the independent check writes this file. -/

open Finset

namespace Erdos151

/-- The permutations of the marks for the piece [0, 0, 1, 0, 0]. -/
def Multi.renames_00100 : Fin 0 → (Fin 6 → Fin 6) :=
  ![]

/-- The representatives for the piece [0, 0, 1, 0, 0]. -/
def Multi.reps_00100 : Fin 0 → Fin 21 :=
  ![]

/-- The piece [0, 0, 1, 0, 0] has 0 multigraphs. -/
theorem Multi.len_00100 : (Multi.piece [0, 0, 1, 0, 0]).length = 0 := by
  decide +kernel

/-- The encodings of the piece [0, 0, 1, 0, 0] are those of the independent check. -/
theorem Multi.enc_00100 : (Multi.piece [0, 0, 1, 0, 0]).map Multi.encode =
    [] := by
  decide +kernel

/-- Every permutation of the piece [0, 0, 1, 0, 0] is fit. -/
theorem Multi.ok_00100 : ∀ j : Fin 0, Multi.Good (Multi.renames_00100 j) := fun j => Fin.elim0 j

/-- The permutation carries the multigraph of the piece [0, 0, 1, 0, 0] to the
multigraph of double labels of its representative. -/
theorem Multi.cov_00100 : ∀ j : Fin 0, ∀ a b : Fin 6,
    (Multi.piece [0, 0, 1, 0, 0]).get (Fin.cast Multi.len_00100.symm j) (Multi.renames_00100 j a) (Multi.renames_00100 j b) =
      Config.mult (silentConfigOf (Multi.reps_00100 j)) a b := fun j => Fin.elim0 j

/-- Every multigraph of the piece [0, 0, 1, 0, 0] is carried to the multigraph of
double labels of a representative. -/
theorem Multi.covered_00100 : ∀ χ ∈ Multi.piece [0, 0, 1, 0, 0],
    ∃ f i, Multi.Good f ∧ ∀ a b : Fin 6, χ (f a) (f b) = Config.mult (silentConfigOf i) a b := by
  intro χ hχ
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hχ
  rw [Multi.len_00100] at hj
  exact absurd hj (Nat.not_lt_zero j)

/-- The permutations of the marks for the piece [0, 0, 1, 0, 1]. -/
def Multi.renames_00101 : Fin 29 → (Fin 6 → Fin 6) :=
  ![
    ![1, 0, 2, 4, 3, 5], ![0, 1, 2, 4, 3, 5], ![1, 0, 2, 3, 4, 5],
    ![0, 1, 2, 4, 3, 5], ![1, 0, 2, 3, 5, 4], ![1, 0, 2, 3, 5, 4],
    ![1, 0, 2, 5, 3, 4], ![0, 1, 2, 4, 3, 5], ![0, 1, 2, 4, 3, 5],
    ![0, 1, 2, 4, 5, 3], ![0, 1, 2, 4, 5, 3], ![1, 0, 2, 5, 4, 3],
    ![0, 1, 2, 4, 5, 3], ![1, 0, 2, 4, 5, 3], ![0, 1, 4, 2, 3, 5],
    ![1, 0, 4, 3, 2, 5], ![0, 1, 4, 2, 3, 5], ![0, 1, 2, 4, 3, 5],
    ![0, 1, 2, 4, 3, 5], ![0, 1, 2, 4, 3, 5], ![0, 1, 2, 4, 3, 5],
    ![0, 1, 2, 4, 5, 3], ![0, 1, 2, 4, 5, 3], ![0, 1, 4, 2, 5, 3],
    ![1, 0, 4, 5, 2, 3], ![0, 1, 4, 2, 5, 3], ![1, 0, 4, 5, 3, 2],
    ![1, 0, 4, 3, 5, 2], ![1, 0, 4, 3, 5, 2]
  ]

/-- The representatives for the piece [0, 0, 1, 0, 1]. -/
def Multi.reps_00101 : Fin 29 → Fin 21 :=
  ![
    12, 11, 10, 10, 18, 17, 18, 9, 8, 9, 10, 10, 11, 12, 10, 10, 11, 16, 13, 14, 15,
    13, 16, 11, 10, 10, 18, 17, 18
  ]

/-- The piece [0, 0, 1, 0, 1] has 29 multigraphs. -/
theorem Multi.len_00101 : (Multi.piece [0, 0, 1, 0, 1]).length = 29 := by
  decide +kernel

/-- The encodings of the piece [0, 0, 1, 0, 1] are those of the independent check. -/
theorem Multi.enc_00101 : (Multi.piece [0, 0, 1, 0, 1]).map Multi.encode =
    [
    19267856, 22364432, 69550352, 270090512, 25461008, 72646928, 273187088, 23138576, 70324496, 270864656, 26235152, 73421072, 273961232,
    274735376, 38864144, 86050064, 286590224, 41960720, 89146640, 136332560, 289686800, 336872720, 537412880, 290460944, 337646864, 538187024,
    306186512, 353372432, 553912592
  ] := by
  decide +kernel

/-- Every permutation of the piece [0, 0, 1, 0, 1] is fit. -/
theorem Multi.ok_00101 : ∀ j : Fin 29, Multi.Good (Multi.renames_00101 j) := by
  decide +kernel

/-- The permutation carries the multigraph of the piece [0, 0, 1, 0, 1] to the
multigraph of double labels of its representative. -/
theorem Multi.cov_00101 : ∀ j : Fin 29, ∀ a b : Fin 6,
    (Multi.piece [0, 0, 1, 0, 1]).get (Fin.cast Multi.len_00101.symm j) (Multi.renames_00101 j a) (Multi.renames_00101 j b) =
      Config.mult (silentConfigOf (Multi.reps_00101 j)) a b := by
  decide +kernel

/-- Every multigraph of the piece [0, 0, 1, 0, 1] is carried to the multigraph of
double labels of a representative. -/
theorem Multi.covered_00101 : ∀ χ ∈ Multi.piece [0, 0, 1, 0, 1],
    ∃ f i, Multi.Good f ∧ ∀ a b : Fin 6, χ (f a) (f b) = Config.mult (silentConfigOf i) a b := by
  intro χ hχ
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hχ
  rw [Multi.len_00101] at hj
  refine ⟨Multi.renames_00101 ⟨j, hj⟩, Multi.reps_00101 ⟨j, hj⟩, Multi.ok_00101 _, fun a b => ?_⟩
  rw [← he]
  exact Multi.cov_00101 ⟨j, hj⟩ a b

/-- The permutations of the marks for the piece [0, 0, 1, 1, 0]. -/
def Multi.renames_00110 : Fin 29 → (Fin 6 → Fin 6) :=
  ![
    ![1, 0, 2, 3, 4, 5], ![1, 0, 2, 3, 4, 5], ![1, 0, 2, 4, 3, 5],
    ![1, 0, 2, 3, 5, 4], ![0, 1, 2, 5, 3, 4], ![0, 1, 2, 5, 3, 4],
    ![1, 0, 2, 5, 3, 4], ![1, 0, 2, 4, 5, 3], ![0, 1, 2, 5, 4, 3],
    ![0, 1, 2, 5, 4, 3], ![0, 1, 2, 5, 3, 4], ![0, 1, 2, 5, 3, 4],
    ![0, 1, 2, 5, 4, 3], ![1, 0, 2, 5, 4, 3], ![0, 1, 2, 5, 3, 4],
    ![0, 1, 2, 5, 3, 4], ![0, 1, 2, 5, 3, 4], ![0, 1, 2, 5, 4, 3],
    ![0, 1, 2, 5, 3, 4], ![0, 1, 2, 5, 4, 3], ![1, 0, 5, 3, 2, 4],
    ![0, 1, 5, 2, 3, 4], ![0, 1, 5, 2, 3, 4], ![1, 0, 5, 4, 2, 3],
    ![0, 1, 5, 2, 4, 3], ![0, 1, 5, 2, 4, 3], ![1, 0, 5, 3, 4, 2],
    ![1, 0, 5, 4, 3, 2], ![1, 0, 5, 3, 4, 2]
  ]

/-- The representatives for the piece [0, 0, 1, 1, 0]. -/
def Multi.reps_00110 : Fin 29 → Fin 21 :=
  ![
    17, 18, 18, 10, 11, 10, 12, 10, 10, 11, 8, 9, 9, 12, 14, 13, 16, 13, 15, 16, 10,
    10, 11, 10, 11, 10, 17, 18, 18
  ]

/-- The piece [0, 0, 1, 1, 0] has 29 multigraphs. -/
theorem Multi.len_00110 : (Multi.piece [0, 0, 1, 1, 0]).length = 29 := by
  decide +kernel

/-- The encodings of the piece [0, 0, 1, 1, 0] are those of the independent check. -/
theorem Multi.enc_00110 : (Multi.piece [0, 0, 1, 1, 0]).map Multi.encode =
    [
    22413392, 69599312, 270139472, 25509968, 72695888, 273236048, 75792464, 26284112, 73470032, 274010192, 29380688, 76566608, 277106768,
    277880912, 42009680, 89195600, 136381520, 289735760, 336921680, 537461840, 92292176, 139478096, 340018256, 293606480, 340792400, 541332560,
    356517968, 403703888, 604244048
  ] := by
  decide +kernel

/-- Every permutation of the piece [0, 0, 1, 1, 0] is fit. -/
theorem Multi.ok_00110 : ∀ j : Fin 29, Multi.Good (Multi.renames_00110 j) := by
  decide +kernel

/-- The permutation carries the multigraph of the piece [0, 0, 1, 1, 0] to the
multigraph of double labels of its representative. -/
theorem Multi.cov_00110 : ∀ j : Fin 29, ∀ a b : Fin 6,
    (Multi.piece [0, 0, 1, 1, 0]).get (Fin.cast Multi.len_00110.symm j) (Multi.renames_00110 j a) (Multi.renames_00110 j b) =
      Config.mult (silentConfigOf (Multi.reps_00110 j)) a b := by
  decide +kernel

/-- Every multigraph of the piece [0, 0, 1, 1, 0] is carried to the multigraph of
double labels of a representative. -/
theorem Multi.covered_00110 : ∀ χ ∈ Multi.piece [0, 0, 1, 1, 0],
    ∃ f i, Multi.Good f ∧ ∀ a b : Fin 6, χ (f a) (f b) = Config.mult (silentConfigOf i) a b := by
  intro χ hχ
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hχ
  rw [Multi.len_00110] at hj
  refine ⟨Multi.renames_00110 ⟨j, hj⟩, Multi.reps_00110 ⟨j, hj⟩, Multi.ok_00110 _, fun a b => ?_⟩
  rw [← he]
  exact Multi.cov_00110 ⟨j, hj⟩ a b

end Erdos151
