import MathProofs.Erdos151.RamseyDoubleGraphs

/-! The kernel checks of some pieces of the enumeration of the multigraphs
of double labels over the five pairs of the mark 0. The generator
`double_graphs.py` of the independent check writes this file. -/

open Finset

namespace Erdos151

/-- The permutations of the marks for the piece [1, 0, 1, 0, 0]. -/
def Multi.renames_10100 : Fin 21 → (Fin 6 → Fin 6) :=
  ![
    ![0, 1, 4, 2, 5, 3], ![0, 1, 4, 2, 5, 3], ![0, 1, 2, 4, 5, 3],
    ![0, 1, 2, 4, 5, 3], ![0, 1, 2, 4, 5, 3], ![0, 1, 2, 4, 5, 3],
    ![0, 1, 2, 5, 4, 3], ![0, 1, 5, 2, 4, 3], ![0, 1, 5, 2, 4, 3],
    ![0, 1, 2, 5, 4, 3], ![0, 1, 2, 5, 4, 3], ![0, 1, 2, 5, 4, 3],
    ![0, 1, 4, 2, 5, 3], ![0, 1, 5, 2, 4, 3], ![0, 1, 2, 4, 5, 3],
    ![0, 1, 4, 5, 2, 3], ![0, 1, 4, 5, 2, 3], ![0, 1, 5, 4, 2, 3],
    ![0, 1, 4, 5, 2, 3], ![0, 1, 5, 4, 2, 3], ![0, 1, 4, 5, 2, 3]
  ]

/-- The representatives for the piece [1, 0, 1, 0, 0]. -/
def Multi.reps_10100 : Fin 21 → Fin 21 :=
  ![
    4, 1, 2, 3, 1, 4, 2, 1, 4, 1, 3, 4, 0, 0, 0, 4, 3, 4, 1, 1, 2
  ]

/-- The piece [1, 0, 1, 0, 0] has 21 multigraphs. -/
theorem Multi.len_10100 : (Multi.piece [1, 0, 1, 0, 0]).length = 21 := by
  decide +kernel

/-- The encodings of the piece [1, 0, 1, 0, 0] are those of the independent check. -/
theorem Multi.enc_10100 : (Multi.piece [1, 0, 1, 0, 0]).map Multi.encode =
    [
    43057169, 90243089, 137429009, 290783249, 337969169, 538509329, 46153745, 93339665, 140525585, 293879825, 341065745, 541605905, 294653969,
    341839889, 542380049, 310379537, 357565457, 404751377, 558105617, 605291537, 805831697
  ] := by
  decide +kernel

/-- Every permutation of the piece [1, 0, 1, 0, 0] is fit. -/
theorem Multi.ok_10100 : ∀ j : Fin 21, Multi.Good (Multi.renames_10100 j) := by
  decide +kernel

/-- The permutation carries the multigraph of the piece [1, 0, 1, 0, 0] to the
multigraph of double labels of its representative. -/
theorem Multi.cov_10100 : ∀ j : Fin 21, ∀ a b : Fin 6,
    (Multi.piece [1, 0, 1, 0, 0]).get (Fin.cast Multi.len_10100.symm j) (Multi.renames_10100 j a) (Multi.renames_10100 j b) =
      Config.mult (silentConfigOf (Multi.reps_10100 j)) a b := by
  decide +kernel

/-- Every multigraph of the piece [1, 0, 1, 0, 0] is carried to the multigraph of
double labels of a representative. -/
theorem Multi.covered_10100 : ∀ χ ∈ Multi.piece [1, 0, 1, 0, 0],
    ∃ f i, Multi.Good f ∧ ∀ a b : Fin 6, χ (f a) (f b) = Config.mult (silentConfigOf i) a b := by
  intro χ hχ
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hχ
  rw [Multi.len_10100] at hj
  refine ⟨Multi.renames_10100 ⟨j, hj⟩, Multi.reps_10100 ⟨j, hj⟩, Multi.ok_10100 _, fun a b => ?_⟩
  rw [← he]
  exact Multi.cov_10100 ⟨j, hj⟩ a b

/-- The permutations of the marks for the piece [1, 1, 0, 0, 0]. -/
def Multi.renames_11000 : Fin 21 → (Fin 6 → Fin 6) :=
  ![
    ![0, 1, 3, 4, 5, 2], ![0, 1, 4, 3, 5, 2], ![0, 1, 4, 3, 5, 2],
    ![0, 1, 3, 4, 5, 2], ![0, 1, 3, 4, 5, 2], ![0, 1, 3, 4, 5, 2],
    ![0, 1, 5, 3, 4, 2], ![0, 1, 5, 3, 4, 2], ![0, 1, 3, 5, 4, 2],
    ![0, 1, 3, 5, 4, 2], ![0, 1, 3, 5, 4, 2], ![0, 1, 3, 5, 4, 2],
    ![0, 1, 5, 4, 3, 2], ![0, 1, 4, 5, 3, 2], ![0, 1, 4, 5, 3, 2],
    ![0, 1, 5, 4, 3, 2], ![0, 1, 4, 5, 3, 2], ![0, 1, 4, 5, 3, 2],
    ![0, 1, 5, 3, 4, 2], ![0, 1, 4, 3, 5, 2], ![0, 1, 3, 4, 5, 2]
  ]

/-- The representatives for the piece [1, 1, 0, 0, 0]. -/
def Multi.reps_11000 : Fin 21 → Fin 21 :=
  ![
    2, 1, 4, 1, 3, 4, 4, 1, 2, 3, 1, 4, 4, 3, 4, 1, 1, 2, 0, 0, 0
  ]

/-- The piece [1, 1, 0, 0, 0] has 21 multigraphs. -/
theorem Multi.len_11000 : (Multi.piece [1, 1, 0, 0, 0]).length = 21 := by
  decide +kernel

/-- The encodings of the piece [1, 1, 0, 0, 0] are those of the independent check. -/
theorem Multi.enc_11000 : (Multi.piece [1, 1, 0, 0, 0]).map Multi.encode =
    [
    58785797, 105971717, 153157637, 306511877, 353697797, 554237957, 109068293, 156254213, 203440133, 356794373, 403980293, 604520453, 310382597,
    357568517, 404754437, 558108677, 605294597, 805834757, 373294085, 420480005, 621020165
  ] := by
  decide +kernel

/-- Every permutation of the piece [1, 1, 0, 0, 0] is fit. -/
theorem Multi.ok_11000 : ∀ j : Fin 21, Multi.Good (Multi.renames_11000 j) := by
  decide +kernel

/-- The permutation carries the multigraph of the piece [1, 1, 0, 0, 0] to the
multigraph of double labels of its representative. -/
theorem Multi.cov_11000 : ∀ j : Fin 21, ∀ a b : Fin 6,
    (Multi.piece [1, 1, 0, 0, 0]).get (Fin.cast Multi.len_11000.symm j) (Multi.renames_11000 j a) (Multi.renames_11000 j b) =
      Config.mult (silentConfigOf (Multi.reps_11000 j)) a b := by
  decide +kernel

/-- Every multigraph of the piece [1, 1, 0, 0, 0] is carried to the multigraph of
double labels of a representative. -/
theorem Multi.covered_11000 : ∀ χ ∈ Multi.piece [1, 1, 0, 0, 0],
    ∃ f i, Multi.Good f ∧ ∀ a b : Fin 6, χ (f a) (f b) = Config.mult (silentConfigOf i) a b := by
  intro χ hχ
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hχ
  rw [Multi.len_11000] at hj
  refine ⟨Multi.renames_11000 ⟨j, hj⟩, Multi.reps_11000 ⟨j, hj⟩, Multi.ok_11000 _, fun a b => ?_⟩
  rw [← he]
  exact Multi.cov_11000 ⟨j, hj⟩ a b

/-- The permutations of the marks for the piece [2, 0, 0, 0, 0]. -/
def Multi.renames_20000 : Fin 10 → (Fin 6 → Fin 6) :=
  ![
    ![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 4],
    ![0, 1, 2, 3, 5, 4], ![0, 1, 2, 4, 3, 5], ![0, 1, 2, 3, 4, 5],
    ![0, 1, 2, 5, 3, 4], ![0, 1, 2, 4, 5, 3], ![0, 1, 2, 5, 4, 3],
    ![0, 1, 2, 4, 5, 3]
  ]

/-- The representatives for the piece [2, 0, 0, 0, 0]. -/
def Multi.reps_20000 : Fin 10 → Fin 21 :=
  ![
    7, 6, 6, 7, 6, 5, 6, 6, 6, 7
  ]

/-- The piece [2, 0, 0, 0, 0] has 10 multigraphs. -/
theorem Multi.len_20000 : (Multi.piece [2, 0, 0, 0, 0]).length = 10 := by
  decide +kernel

/-- The encodings of the piece [2, 0, 0, 0, 0] are those of the independent check. -/
theorem Multi.enc_20000 : (Multi.piece [2, 0, 0, 0, 0]).map Multi.encode =
    [
    62914562, 110100482, 157286402, 204472322, 310640642, 357826562, 405012482, 558366722, 605552642, 806092802
  ] := by
  decide +kernel

/-- Every permutation of the piece [2, 0, 0, 0, 0] is fit. -/
theorem Multi.ok_20000 : ∀ j : Fin 10, Multi.Good (Multi.renames_20000 j) := by
  decide +kernel

/-- The permutation carries the multigraph of the piece [2, 0, 0, 0, 0] to the
multigraph of double labels of its representative. -/
theorem Multi.cov_20000 : ∀ j : Fin 10, ∀ a b : Fin 6,
    (Multi.piece [2, 0, 0, 0, 0]).get (Fin.cast Multi.len_20000.symm j) (Multi.renames_20000 j a) (Multi.renames_20000 j b) =
      Config.mult (silentConfigOf (Multi.reps_20000 j)) a b := by
  decide +kernel

/-- Every multigraph of the piece [2, 0, 0, 0, 0] is carried to the multigraph of
double labels of a representative. -/
theorem Multi.covered_20000 : ∀ χ ∈ Multi.piece [2, 0, 0, 0, 0],
    ∃ f i, Multi.Good f ∧ ∀ a b : Fin 6, χ (f a) (f b) = Config.mult (silentConfigOf i) a b := by
  intro χ hχ
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hχ
  rw [Multi.len_20000] at hj
  refine ⟨Multi.renames_20000 ⟨j, hj⟩, Multi.reps_20000 ⟨j, hj⟩, Multi.ok_20000 _, fun a b => ?_⟩
  rw [← he]
  exact Multi.cov_20000 ⟨j, hj⟩ a b

end Erdos151
