import MathProofs.DyadicRank.StoredOperandBank
import MathProofs.DyadicRank.StoredNetTable

/-! Traverse the bank in the field compiler's actual layout, including
the unused half and all padded entries. Each row has its final up step. -/
noncomputable section
namespace DyadicRank.StoredOperand
open StoredLayer (tokens stream)
open StoredBuild (Col Cells bank)
open StoredCoeff (Packet)
open StoredNet (Layout flatten)
open Tape (Formula)
variable {X I : Type} {n j R : ℕ}

def emit (f : X → Packet I) : List X → Packet I
  | [] => ([],0)
  | x::xs =>
    let a := f x
    let t := emit f xs
    (a.1 ++ [.up] ++ t.1,a.2+t.2)

theorem emit_spec (f : X → Packet I) (a : X → Formula I) (h : ∀ x, (f x).1 = tokens (a x))
    (xs : List X) :
    (emit f xs).1 = stream (xs.map a) ∧
      (emit f xs).2 = (xs.map (fun x => (f x).2)).sum := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp only [emit,h,ih.1,ih.2,List.map_cons,stream,List.sum_cons,and_self]

def table (s t : Finset (Fin n)) (R : ℕ) (g : Fin j → List (SourcePair n I)) :=
  emit (fetch s t R g) (List.ofFn (Layout.number (X := Cells s t j R)).symm)

theorem table_spec (s t : Finset (Fin n)) (R : ℕ) {a : Fin j → Col n I}
    {g : Fin j → List (SourcePair n I)} {c : Fin n → ℕ}
    (h : ∀ i, List.Forall₂ (Match c) (a i) (g i)) :
    let z := table s t R g
    z.1 = stream (flatten (bank s t R a)) ∧
      z.2 ≤ ((∑ x ∈ s, c x)+(∑ y ∈ t, c y))*(2*j*R) := by
  let e := (Layout.number (X := Cells s t j R)).symm
  obtain ⟨he,hc⟩ := emit_spec (fetch s t R g) (bank s t R a) (fetch_eq h) (List.ofFn e)
  rw [List.map_ofFn] at he
  rw [List.map_ofFn,Fin.sum_ofFn] at hc
  have hu : (table s t R g).2 = ∑ z, (fetch s t R g z).2 :=
    hc.trans (e.sum_comp (fun z => (fetch s t R g z).2))
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at hu
  refine ⟨he,hu.trans_le ?_⟩
  exact (Nat.add_le_add (side_le h _) (side_le h _)).trans_eq (by ring)

end DyadicRank.StoredOperand
