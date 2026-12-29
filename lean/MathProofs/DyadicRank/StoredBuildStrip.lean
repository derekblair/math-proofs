import MathProofs.DyadicRank.StoredPivotField
import MathProofs.DyadicRank.FormulaOrder

/-! Emit the actual field factors as syntax. The width counts the
whole formula tree for a numeral, without hash-consing any subterms. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Tape Tape.Formula Tape.Ram
open Hier (Strip entry mapStrip map_entry)
open Route (Input)
variable {I K : Type} {n b q : ℕ}

abbrev Col (n : ℕ) (I : Type) := Strip (Fin n) (Formula I)
abbrev Row (n : ℕ) (I : Type) := Fin n → Formula I

def readCols [CommRing K] (v : I → K) (w : Col n I) : Strip (Fin n) K :=
  w.map fun a => (fun x => value v (a.1 x),fun y => value v (a.2 y))

def Fits (c : Fin n → ℕ) (w : Col n I) :=
  ∀ a ∈ w, ∀ x, (SimpleFormula (a.1 x) ∧ (a.1 x).size ≤ c x) ∧
    (SimpleFormula (a.2 x) ∧ (a.2 x).size ≤ c x)

theorem digit_size (b z : ℕ) : (StoredDigit.numeral (I := I) b z).size ≤ 6*b+1 := by
  induction b generalizing z with
  | zero => exact le_rfl
  | succ b ih =>
    have h := ih (z/2)
    rw [StoredDigit.numeral]
    split <;> simp only [StoredDigit.twice,size] <;> omega

variable [Fact q.Prime]

def factors (I : Type) (q : ℕ) [Fact q.Prime] (b : ℕ) (N : Input n)
    (s t : Finset (Fin n)) : Col n I :=
  (StoredPivot.strip (ZMod q) N s t).map fun a =>
    (fun x => StoredDigit.numeral b (a.1 x).val,fun y => StoredDigit.numeral b (a.2 y).val)

theorem factors_spec (I : Type) (b : ℕ) (N : Input n) (s t : Finset (Fin n)) :
    (factors I q b N s t).length ≤ StoredCut.rank N s t ∧
      Fits (fun _ => 6*b+1) (factors I q b N s t) := by
  constructor
  · rw [factors,List.length_map]
    exact (StoredPivot.strip_spec (q := q) N s t).1
  intro a ha x
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
  exact ⟨⟨StoredDigit.simple _ _,digit_size _ _⟩,StoredDigit.simple _ _,digit_size _ _⟩

theorem factors_eq (hq : q ≤ 2^b) (N : Input n) (s t : Finset (Fin n))
    (v : I → DualNumber (ZMod q)) {x y : Fin n} (hx : x ∈ s) (hy : y ∈ t) :
    entry (readCols v (factors I q b N s t)) x y = Sparse.edge (DualNumber (ZMod q)) N x y := by
  let f := algebraMap (ZMod q) (DualNumber (ZMod q))
  have hd (z : ZMod q) : value v (StoredDigit.numeral b z.val) = f z := by
    rw [StoredDigit.numeral_eq v (z.val_lt.trans_le hq),← map_natCast f,ZMod.natCast_zmod_val]
  have he : readCols v (factors I q b N s t) = mapStrip f (StoredPivot.strip (ZMod q) N s t) := by
    simp only [readCols,factors,List.map_map,Function.comp_def,hd,mapStrip]
  rw [he,map_entry,(StoredPivot.strip_spec (q := q) N s t).2 x hx y hy]
  simp [Sparse.edge,apply_ite f]

end DyadicRank.StoredBuild
