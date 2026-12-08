import Haar319UpperUnits
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice

namespace Haar319Matrix

abbrev F251 := ZMod 251
abbrev UT8 := upperUnit (R := F251) (n := 7)

def weightsA (_ : Fin 8) : F251 := 1
def weightsB (j : Fin 8) : F251 := (![0,3,5,11,17,37,67,101] : Fin 8 → F251) j

def genA : UT8 := upperPort weightsA
def genB : UT8 := upperPort weightsB

def genGroup : Subgroup UT8 :=
  Subgroup.closure ({genA,genB} : Set UT8)

def port (j : Fin 3) : genGroup :=
  if j = 0 then 1
  else if j = 1 then ⟨genA, Subgroup.subset_closure (by simp)⟩
  else ⟨genB, Subgroup.subset_closure (by simp)⟩

def asMatrix (u : genGroup) : Sq 7 F251 :=
  (((u : UT8) : (Sq 7 F251)ˣ) : Sq 7 F251)

theorem asMatrix_upper (u : genGroup) : UpperOne (asMatrix u) :=
  (u.val.property).1

theorem asMatrix_mul (u v : genGroup) : asMatrix (u*v) = asMatrix u * asMatrix v := rfl

theorem asMatrix_inj : Function.Injective asMatrix := by
  intro u v e
  apply Subtype.ext
  apply Subtype.ext
  exact Units.ext e

/-- Canonical row-major ordering of the strictly upper entries. -/
def coordinates : Array (Fin 8 × Fin 8) :=
  ((List.finRange 8).flatMap fun i => ((List.finRange 8).filter (i < ·)).map (i, ·)).toArray

def index (i j : Fin 8) : Nat := i.val*(15-i.val)/2+j.val-i.val-1

theorem coordinates_size : coordinates.size = 28 := by decide +kernel

theorem index_coordinates : ∀ i j : Fin 8, i < j →
    ∃ k : Fin coordinates.size, k.val = index i j ∧ coordinates[k] = (i,j) := by
  decide +kernel

def pack (A : Sq 7 F251) : Array Nat := coordinates.map (fun (i,j) => (A i j).val)

theorem pack_size (A : Sq 7 F251) : (pack A).size = 28 := by
  simp [pack, coordinates_size]

theorem pack_entry (A : Sq 7 F251) (i j : Fin 8) (h : i < j) :
    (pack A)[index i j]! = (A i j).val := by
  obtain ⟨k,hk,hat⟩ := index_coordinates i j h
  rw [← hk]
  have hb : k.val < (pack A).size := by
    simp only [pack, Array.size_map]
    exact k.isLt
  rw [getElem!_pos (pack A) k.val hb]
  simp only [pack, Array.getElem_map]
  change (A coordinates[k].1 coordinates[k].2).val = (A i j).val
  rw [hat]

theorem pack_inj_upper {A B : Sq 7 F251} (a : UpperOne A) (b : UpperOne B)
    (e : pack A = pack B) : A = B := by
  ext i j
  rcases lt_trichotomy i j with h|h|h
  · have ev := congrArg (fun q : Array Nat => q[index i j]!) e
    rw [pack_entry A i j h, pack_entry B i j h] at ev
    exact ZMod.val_injective 251 ev
  · subst j
    rw [a.2,b.2]
  · rw [a.1 _ _ h,b.1 _ _ h]

#print axioms coordinates_size
#print axioms index_coordinates
#print axioms pack_inj_upper

end Haar319Matrix
