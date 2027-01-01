import MathProofs.DyadicRank.StoredBuildRows
import MathProofs.DyadicRank.StoredBuildPass

/-! Specialize the two projections before receiving a collision
leaf. The lists drive the membership tests, including every miss. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Finset Tape Tape.Formula
open Route (Input)
variable {I : Type} {n : ℕ}

def applyRow (l : List (Fin n)) (z u : Row n I) :=
  collect (fun i => node true (u i) (z i)) l

def outgoing (B : Lists n) (s : Finset (Fin n)) (w : Col n I) : Carry n I :=
  fun z => w.map fun a => (fun x => applyRow (screen (B.rows x) s) z a.1,a.2)

def incoming (B : Lists n) (t : Finset (Fin n)) (w : Col n I) : Carry n I :=
  fun z => w.map fun a => (a.1,fun y => applyRow (screen (B.cols y) t) z a.2)

def lower (B : Lists n) (t : Finset (Fin n)) (C : Carry n I) (w : Col n I) : Carry n I :=
  fun z => C z ++ incoming B t w z

def across (B : Lists n) (s t : Finset (Fin n)) (C : Carry n I) (w : Col n I) : Carry n I :=
  fun z => C z ++ outgoing B s w z ++ incoming B t w z

theorem incoming_eq (N : Input n) (t : Finset (Fin n)) (w : Col n I) (z : Row n I) :
    incoming (prepare N).1 t w z = sendIn N t z w := by
  simp only [incoming,applyRow,prepare,screen_eq,sendIn,project]

theorem outgoing_eq (N : Input n) (s : Finset (Fin n)) (w : Col n I) (z : Row n I) :
    outgoing (prepare N).1 s w z = sendOut N s z w := by
  simp only [outgoing,applyRow,row_eq,sendOut,project]

theorem lower_eq (N : Input n) (t : Finset (Fin n)) (C : Carry n I) (w : Col n I) :
    lower (prepare N).1 t C w = child N t C w := by
  funext z
  rw [lower,child,incoming_eq]

theorem across_eq (N : Input n) (s t : Finset (Fin n)) (C : Carry n I) (w : Col n I) :
    across (prepare N).1 s t C w = full N s t C w := by
  funext z
  rw [across,full,incoming_eq,outgoing_eq]

end DyadicRank.StoredBuild
