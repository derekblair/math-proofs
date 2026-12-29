import MathProofs.DyadicRank.StoredBuildOperators

/-! Two bodies for the same local table. Expansion combines the
shore sums once per tuple. Reconstruction reads one pair at a time. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Tape Tape.Formula
open StoredJet (Site)
variable {n j p R : ℕ} {s t : Finset (Fin n)}

abbrev Wire (s t : Finset (Fin n)) (p j R : ℕ) := Site n p ⊕ Cells s t j R

def src (s t : Finset (Fin n)) (x : Fin s.card) (i : Fin j) (k : Fin R) :
    Formula (Wire s t p j R) := .leaf (.inr (address s t false (.inl x) i k))

def dst (s t : Finset (Fin n)) (y : Fin t.card) (i : Fin j) (k : Fin R) :
    Formula (Wire s t p j R) := .leaf (.inr (address s t true (.inr y) i k))

def expand (s t : Finset (Fin n)) (p j R : ℕ) : Formula (Wire s t p j R) :=
  collect (fun f : Fin j → Fin R =>
    node true
      (addAll fun x => node true (.leaf (.inl (.inl false,vertex s x)))
        (mulAll fun i => src s t x i (f i)))
      (addAll fun y => node true (.leaf (.inl (.inl true,vertex t y)))
        (mulAll fun i => dst s t y i (f i)))) (tuples R j)

def direct (s t : Finset (Fin n)) (p j R : ℕ) : Formula (Wire s t p j R) :=
  addAll fun x => addAll fun y =>
    node true
      (node true (.leaf (.inl (.inl false,vertex s x))) (.leaf (.inl (.inl true,vertex t y))))
      (mulAll fun i : Fin j => addAll fun k : Fin R => node true (src s t x i k) (dst s t y i k))

def tupleFee (a b j R : ℕ) := 3+R^j*(4+(a+b)*(5+3*j))
def pairFee (a b j R : ℕ) := 3+a*(2+b*(8+j*(6*R+2)))

def body (s t : Finset (Fin n)) (p j R : ℕ) :=
  if tupleFee s.card t.card j R ≤ pairFee s.card t.card j R
    then expand s t p j R else direct s t p j R

def rectangle (s t : Finset (Fin n)) (R : ℕ) (a : Fin j → Col n (Site n p)) :
    Block (Site n p) := .atom (bank s t R a) (body s t p j R)

end DyadicRank.StoredBuild
