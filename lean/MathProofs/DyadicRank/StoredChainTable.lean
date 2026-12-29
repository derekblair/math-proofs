import MathProofs.DyadicRank.StoredChainMass
import MathProofs.DyadicRank.StoredChainSum
import MathProofs.DyadicRank.StoredBindProgram

/-! The two banks contain the open and closed successors of every
vertex, with a separate segment for every merged head. -/
namespace DyadicRank.StoredChain
open Finset Tape Tape.Formula Tape.Ram
open Route (Input Panel)
open StoredJet (Site)
open StoredBind (Aux)
open Sieve.Pinned (middleInputs)
open Sieve.Pinned.Discovery (keys prepare keys_spec mem_keys)
variable {n p : ℕ}

abbrev Cell (n p : ℕ) := Aux (boxes p*n)
abbrev Wire (n p : ℕ) := Site n p ⊕ Cell n p
abbrev Expr (n p : ℕ) := Formula (Wire n p)

def cell (side : Bool) (t : Fin (boxes p)) (x : Fin n) : Cell n p :=
  (side,finProdFinEquiv (t,x))

def headRow (n p : ℕ) := rows p (middleInputs n p)

def images (b : Panel n) (side : Bool) (x : Fin n) :=
  if side then x :: keys b x else keys b x

def table (b : Panel n) (p : ℕ) (c : Cell n p) : Formula (Site n p) :=
  let u : Fin (boxes p) × Fin n := finProdFinEquiv.symm c.2
  collect (headRow n p u.1) (images b c.1 u.2)

theorem at_cell (b : Panel n) (side : Bool) (t : Fin (boxes p)) (x : Fin n) :
    table b p (cell side t x) = collect (headRow n p t) (images b side x) := by
  simp only [table,cell,Equiv.symm_apply_apply]

theorem head_spec (t : Fin (boxes p)) (x : Fin n) :
    SimpleFormula (headRow n p t x) ∧ (headRow n p t x).size + 1 ≤ 3*p := by
  have hw : weight (middleInputs n p) x = 3*p := by
    simp only [weight,middleInputs,size,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
    <;> ring
  rw [← hw]
  exact rows_spec p (middleInputs n p) x (fun _ => True.intro) t

theorem table_simple (b : Panel n) (p : ℕ) (c : Cell n p) :
    SimpleFormula (table b p c) := by
  unfold table
  exact (collect_simple_iff _ _).mpr fun x _ => (head_spec _ x).1

end DyadicRank.StoredChain
