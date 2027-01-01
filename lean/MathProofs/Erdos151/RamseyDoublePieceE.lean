import MathProofs.Erdos151.RamseyDoubleGraphs

/-! The kernel checks of some pieces of the enumeration of the multigraphs
of double labels over the five pairs of the mark 0. The generator
`double_graphs.py` of the independent check writes this file. -/

open Finset

namespace Erdos151

/-- The permutations of the marks for the piece [0, 1, 0, 1, 0]. -/
def Multi.renames_01010 : Fin 29 → (Fin 6 → Fin 6) :=
  ![
    ![1, 0, 3, 2, 4, 5], ![1, 0, 3, 2, 4, 5], ![1, 0, 3, 4, 2, 5],
    ![0, 1, 3, 5, 2, 4], ![1, 0, 3, 2, 5, 4], ![0, 1, 3, 5, 2, 4],
    ![1, 0, 3, 5, 2, 4], ![0, 1, 3, 5, 2, 4], ![0, 1, 3, 5, 2, 4],
    ![0, 1, 3, 5, 2, 4], ![0, 1, 3, 5, 2, 4], ![0, 1, 3, 5, 4, 2],
    ![0, 1, 3, 5, 4, 2], ![0, 1, 5, 3, 2, 4], ![1, 0, 5, 2, 3, 4],
    ![0, 1, 5, 3, 2, 4], ![1, 0, 5, 4, 2, 3], ![1, 0, 5, 2, 4, 3],
    ![1, 0, 5, 2, 4, 3], ![0, 1, 3, 5, 4, 2], ![1, 0, 3, 4, 5, 2],
    ![0, 1, 3, 5, 4, 2], ![0, 1, 3, 5, 2, 4], ![0, 1, 3, 5, 2, 4],
    ![0, 1, 3, 5, 4, 2], ![0, 1, 5, 3, 4, 2], ![1, 0, 5, 4, 3, 2],
    ![0, 1, 5, 3, 4, 2], ![1, 0, 3, 5, 4, 2]
  ]

/-- The representatives for the piece [0, 1, 0, 1, 0]. -/
def Multi.reps_01010 : Fin 29 → Fin 21 :=
  ![
    18, 17, 18, 11, 10, 10, 12, 16, 13, 14, 15, 13, 16, 10, 10, 11, 18, 17, 18, 10, 10,
    11, 9, 8, 9, 11, 10, 10, 12
  ]

/-- The piece [0, 1, 0, 1, 0] has 29 multigraphs. -/
theorem Multi.len_01010 : (Multi.piece [0, 1, 0, 1, 0]).length = 29 := by
  decide +kernel

/-- The encodings of the piece [0, 1, 0, 1, 0] are those of the independent check. -/
theorem Multi.enc_01010 : (Multi.piece [0, 1, 0, 1, 0]).map Multi.encode =
    [
    38142020, 85327940, 285868100, 88424516, 135610436, 336150596, 138707012, 42012740, 89198660, 136384580, 289738820, 336924740, 537464900,
    92295236, 139481156, 340021316, 293609540, 340795460, 541335620, 104924228, 152110148, 352650308, 155206724, 202392644, 402932804, 356521028,
    403706948, 604247108, 419432516
  ] := by
  decide +kernel

/-- Every permutation of the piece [0, 1, 0, 1, 0] is fit. -/
theorem Multi.ok_01010 : ∀ j : Fin 29, Multi.Good (Multi.renames_01010 j) := by
  decide +kernel

/-- The permutation carries the multigraph of the piece [0, 1, 0, 1, 0] to the
multigraph of double labels of its representative. -/
theorem Multi.cov_01010 : ∀ j : Fin 29, ∀ a b : Fin 6,
    (Multi.piece [0, 1, 0, 1, 0]).get (Fin.cast Multi.len_01010.symm j) (Multi.renames_01010 j a) (Multi.renames_01010 j b) =
      Config.mult (silentConfigOf (Multi.reps_01010 j)) a b := by
  decide +kernel

/-- Every multigraph of the piece [0, 1, 0, 1, 0] is carried to the multigraph of
double labels of a representative. -/
theorem Multi.covered_01010 : ∀ χ ∈ Multi.piece [0, 1, 0, 1, 0],
    ∃ f i, Multi.Good f ∧ ∀ a b : Fin 6, χ (f a) (f b) = Config.mult (silentConfigOf i) a b := by
  intro χ hχ
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hχ
  rw [Multi.len_01010] at hj
  refine ⟨Multi.renames_01010 ⟨j, hj⟩, Multi.reps_01010 ⟨j, hj⟩, Multi.ok_01010 _, fun a b => ?_⟩
  rw [← he]
  exact Multi.cov_01010 ⟨j, hj⟩ a b

/-- The permutations of the marks for the piece [0, 1, 1, 0, 0]. -/
def Multi.renames_01100 : Fin 29 → (Fin 6 → Fin 6) :=
  ![
    ![1, 0, 4, 2, 3, 5], ![1, 0, 4, 3, 2, 5], ![1, 0, 4, 2, 3, 5],
    ![0, 1, 4, 5, 2, 3], ![0, 1, 4, 5, 2, 3], ![0, 1, 4, 5, 3, 2],
    ![0, 1, 4, 5, 2, 3], ![0, 1, 4, 5, 3, 2], ![0, 1, 4, 5, 2, 3],
    ![1, 0, 5, 3, 2, 4], ![1, 0, 5, 2, 3, 4], ![1, 0, 5, 2, 3, 4],
    ![0, 1, 4, 5, 2, 3], ![0, 1, 4, 5, 2, 3], ![1, 0, 4, 2, 5, 3],
    ![0, 1, 5, 4, 2, 3], ![0, 1, 5, 4, 2, 3], ![1, 0, 5, 2, 4, 3],
    ![1, 0, 4, 5, 2, 3], ![0, 1, 4, 5, 3, 2], ![0, 1, 4, 5, 3, 2],
    ![1, 0, 4, 3, 5, 2], ![0, 1, 5, 4, 3, 2], ![0, 1, 5, 4, 3, 2],
    ![1, 0, 5, 3, 4, 2], ![0, 1, 4, 5, 2, 3], ![0, 1, 4, 5, 3, 2],
    ![0, 1, 4, 5, 2, 3], ![1, 0, 4, 5, 3, 2]
  ]

/-- The representatives for the piece [0, 1, 1, 0, 0]. -/
def Multi.reps_01100 : Fin 29 → Fin 21 :=
  ![
    18, 18, 17, 16, 15, 16, 13, 13, 14, 18, 18, 17, 11, 10, 10, 10, 11, 10, 12, 10, 11,
    10, 11, 10, 10, 9, 9, 8, 12
  ]

/-- The piece [0, 1, 1, 0, 0] has 29 multigraphs. -/
theorem Multi.len_01100 : (Multi.piece [0, 1, 1, 0, 0]).length = 29 := by
  decide +kernel

/-- The encodings of the piece [0, 1, 1, 0, 0] are those of the independent check. -/
theorem Multi.enc_01100 : (Multi.piece [0, 1, 1, 0, 0]).map Multi.encode =
    [
    38928404, 86114324, 286654484, 42024980, 89210900, 136396820, 289751060, 336936980, 537477140, 92307476, 139493396, 340033556, 290525204,
    337711124, 538251284, 293621780, 340807700, 541347860, 542122004, 306250772, 353436692, 553976852, 356533268, 403719188, 604259348, 557847572,
    605033492, 805573652, 620759060
  ] := by
  decide +kernel

/-- Every permutation of the piece [0, 1, 1, 0, 0] is fit. -/
theorem Multi.ok_01100 : ∀ j : Fin 29, Multi.Good (Multi.renames_01100 j) := by
  decide +kernel

/-- The permutation carries the multigraph of the piece [0, 1, 1, 0, 0] to the
multigraph of double labels of its representative. -/
theorem Multi.cov_01100 : ∀ j : Fin 29, ∀ a b : Fin 6,
    (Multi.piece [0, 1, 1, 0, 0]).get (Fin.cast Multi.len_01100.symm j) (Multi.renames_01100 j a) (Multi.renames_01100 j b) =
      Config.mult (silentConfigOf (Multi.reps_01100 j)) a b := by
  decide +kernel

/-- Every multigraph of the piece [0, 1, 1, 0, 0] is carried to the multigraph of
double labels of a representative. -/
theorem Multi.covered_01100 : ∀ χ ∈ Multi.piece [0, 1, 1, 0, 0],
    ∃ f i, Multi.Good f ∧ ∀ a b : Fin 6, χ (f a) (f b) = Config.mult (silentConfigOf i) a b := by
  intro χ hχ
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hχ
  rw [Multi.len_01100] at hj
  refine ⟨Multi.renames_01100 ⟨j, hj⟩, Multi.reps_01100 ⟨j, hj⟩, Multi.ok_01100 _, fun a b => ?_⟩
  rw [← he]
  exact Multi.cov_01100 ⟨j, hj⟩ a b

/-- The permutations of the marks for the piece [0, 2, 0, 0, 0]. -/
def Multi.renames_02000 : Fin 21 → (Fin 6 → Fin 6) :=
  ![
    ![0, 1, 3, 4, 5, 2], ![0, 1, 4, 3, 5, 2], ![0, 1, 3, 4, 5, 2],
    ![0, 1, 3, 5, 4, 2], ![0, 1, 3, 4, 5, 2], ![0, 1, 3, 4, 5, 2],
    ![0, 1, 5, 3, 4, 2], ![0, 1, 3, 5, 4, 2], ![0, 1, 3, 5, 4, 2],
    ![0, 1, 4, 5, 3, 2], ![0, 1, 4, 3, 5, 2], ![0, 1, 4, 3, 5, 2],
    ![0, 1, 5, 3, 4, 2], ![0, 1, 5, 4, 3, 2], ![0, 1, 5, 3, 4, 2],
    ![0, 1, 5, 4, 3, 2], ![0, 1, 4, 5, 3, 2], ![0, 1, 4, 5, 3, 2],
    ![0, 1, 3, 4, 5, 2], ![0, 1, 3, 5, 4, 2], ![0, 1, 4, 5, 3, 2]
  ]

/-- The representatives for the piece [0, 2, 0, 0, 0]. -/
def Multi.reps_02000 : Fin 21 → Fin 21 :=
  ![
    19, 20, 20, 18, 18, 17, 20, 19, 20, 18, 17, 18, 17, 18, 18, 20, 20, 19, 12, 12, 12
  ]

/-- The piece [0, 2, 0, 0, 0] has 21 multigraphs. -/
theorem Multi.len_02000 : (Multi.piece [0, 2, 0, 0, 0]).length = 21 := by
  decide +kernel

/-- The encodings of the piece [0, 2, 0, 0, 0] are those of the independent check. -/
theorem Multi.enc_02000 : (Multi.piece [0, 2, 0, 0, 0]).map Multi.encode =
    [
    54657032, 101842952, 302383112, 104939528, 152125448, 352665608, 155222024, 202407944, 402948104, 306253832, 353439752, 553979912, 356536328,
    403722248, 604262408, 557850632, 605036552, 805576712, 369165320, 419447816, 620762120
  ] := by
  decide +kernel

/-- Every permutation of the piece [0, 2, 0, 0, 0] is fit. -/
theorem Multi.ok_02000 : ∀ j : Fin 21, Multi.Good (Multi.renames_02000 j) := by
  decide +kernel

/-- The permutation carries the multigraph of the piece [0, 2, 0, 0, 0] to the
multigraph of double labels of its representative. -/
theorem Multi.cov_02000 : ∀ j : Fin 21, ∀ a b : Fin 6,
    (Multi.piece [0, 2, 0, 0, 0]).get (Fin.cast Multi.len_02000.symm j) (Multi.renames_02000 j a) (Multi.renames_02000 j b) =
      Config.mult (silentConfigOf (Multi.reps_02000 j)) a b := by
  decide +kernel

/-- Every multigraph of the piece [0, 2, 0, 0, 0] is carried to the multigraph of
double labels of a representative. -/
theorem Multi.covered_02000 : ∀ χ ∈ Multi.piece [0, 2, 0, 0, 0],
    ∃ f i, Multi.Good f ∧ ∀ a b : Fin 6, χ (f a) (f b) = Config.mult (silentConfigOf i) a b := by
  intro χ hχ
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hχ
  rw [Multi.len_02000] at hj
  refine ⟨Multi.renames_02000 ⟨j, hj⟩, Multi.reps_02000 ⟨j, hj⟩, Multi.ok_02000 _, fun a b => ?_⟩
  rw [← he]
  exact Multi.cov_02000 ⟨j, hj⟩ a b

end Erdos151
