import MathProofs.DyadicRank.StoredBuildWalk
import MathProofs.DyadicRank.StoredBuildRectangle
import MathProofs.DyadicRank.StoredCutTree

/-! Each oriented cut supplies one continuation for its source
child and one complete kernel for its cross rectangle. Only the
outgoing strip is needed to descend. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Finset Tape.Formula
open Hier (entry)
open Route (Input)
open StoredJet (Site)
variable {I K : Type} [CommRing K] {n p : ℕ}

abbrev Carry (n : ℕ) (I : Type) := Row n I → Col n I

def child (N : Input n) (t : Finset (Fin n)) (C : Carry n I) (w : Col n I) :
    Carry n I := fun z => C z ++ sendIn N t z w

def full (N : Input n) (s t : Finset (Fin n)) (C : Carry n I) (w : Col n I)
    (z : Row n I) := C z ++ sendOut N s z w ++ sendIn N t z w

def cross (N : Input n) (s t : Finset (Fin n)) (zs : List (Row n (Site n p)))
    (k : ℕ) (C : Carry n (Site n p)) (w : Col n (Site n p)) :=
  rectangle s t (StoredCut.span k w.length) (fun i => full N s t C w (zs.get i))

def tree (q : ℕ) [Fact q.Prime] (b : ℕ) (N : Input n) (zs : List (Row n (Site n p))) :
    ℕ → List (Fin n) → ℕ → Carry n (Site n p) → Block (Site n p)
  | 0, _, _, _ => .zero
  | d+1, vs, k, C =>
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    let u := factors (Site n p) q b N s t
    let w := factors (Site n p) q b N t s
    let l := tree q b N zs d (left vs) (k+u.length) (child N t C u)
    let r := tree q b N zs d (right vs) (k+w.length) (child N s C w)
    .add (.add (.add l r) (cross N s t zs k C u)) (cross N t s zs k C w)

def walk (N : Input n) (s : Finset (Fin n)) (z : Fin n → K) (x y : Fin n) :=
  ∑ i ∈ s, Sparse.edge K N x i * z i * Sparse.edge K N i y

def Outside (N : Input n) (v : I → K) (s : Finset (Fin n)) (k : ℕ) (C : Carry n I) :=
  ∀ z, (C z).length ≤ k ∧ ∀ x ∈ s, ∀ y ∈ s,
    entry (readCols v (C z)) x y = walk N sᶜ (fun i => value v (z i)) x y

def Accurate (N : Input n) (v : I → K) (s t : Finset (Fin n)) (w : Col n I) :=
  ∀ x ∈ s, ∀ y ∈ t, entry (readCols v w) x y = Sparse.edge K N x y

theorem read_append (v : I → K) (a b : Col n I) (x y : Fin n) :
    entry (readCols v (a ++ b)) x y = entry (readCols v a) x y + entry (readCols v b) x y := by
  simp [readCols,Hier.entry_add]

end DyadicRank.StoredBuild
