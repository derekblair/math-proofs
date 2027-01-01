import MathProofs.DyadicRank.StoredNetBind

/-! A single output and the two-input addition used at branch nodes.
The latter costs two copies and one addition, including relocation. -/
namespace DyadicRank.StoredNet
open Tape (Formula)
open Tape.Formula (value)
open Tape.Ram (SimpleFormula)
variable {I K : Type} [CommRing K]

def scalar (a : Formula I) := table (fun _ : Unit => a)

theorem scalar_valid (K : Type) [CommRing K] (a : Formula I) (ha : SimpleFormula a) :
    (scalar a).Valid K := table_valid K _ (fun _ => ha)

theorem scalar_cost (a : Formula I) : (scalar a).cost = a.size := by
  rw [scalar,table_cost,Finset.sum_const,Finset.card_univ,Fintype.card_unit,one_smul]

theorem scalar_eval (a : Formula I) (v : I → K) : (scalar a).eval v () = value v a := rfl

def joinGate : Formula (Unit ⊕ Unit) := .node false (.leaf (.inl ())) (.leaf (.inr ()))

def plus (a b : Net I Unit) := (a.both b).seq (scalar joinGate)

theorem plus_valid {a b : Net I Unit} (ha : a.Valid K) (hb : b.Valid K) :
    (plus a b).Valid K :=
  (ha.both hb).seq (scalar_valid K joinGate ⟨True.intro,True.intro⟩)

theorem plus_cost (a b : Net I Unit) : (plus a b).cost = a.cost+b.cost+5 := by
  rewrite [plus,Net.seq_cost,Net.both_cost,scalar_cost]
  rfl

theorem plus_eval (a b : Net I Unit) (v : I → K) :
    (plus a b).eval v () = a.eval v () + b.eval v () := rfl

end DyadicRank.StoredNet
