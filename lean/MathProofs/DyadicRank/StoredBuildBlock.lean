import MathProofs.DyadicRank.StoredBindProgram

/-! Each atom binds its own two rows. Addition and negation
combine the returned scalars without exposing any private cells. -/
namespace DyadicRank.StoredBuild
open Tape (Formula)
open Tape.Formula (value)
open Tape.Ram (SimpleFormula)
open StoredBind (Aux mass mass_eq)

inductive Block (I : Type) where
  | zero
  | atom {m : ℕ} (f : Aux m → Formula I) (g : Formula (I ⊕ Aux m))
  | add (a b : Block I)
  | neg (a : Block I)

namespace Block
variable {I R : Type} [CommRing R]

def eval (v : I → R) : Block I → R
  | .zero => 0
  | .atom f g => value (Sum.elim v (fun a => value v (f a))) g
  | .add a b => eval v a + eval v b
  | .neg a => -eval v a

def cost : Block I → ℕ
  | .zero => 1
  | .atom f g => g.size + mass f + 2
  | .add a b => cost a + cost b + 1
  | .neg a => cost a + 2

def Simple : Block I → Prop
  | .zero => True
  | .atom f g => (∀ a, SimpleFormula (f a)) ∧ SimpleFormula g
  | .add a b => Simple a ∧ Simple b
  | .neg a => Simple a

theorem atom_cost {m : ℕ} (f : Aux m → Formula I) (g : Formula (I ⊕ Aux m)) :
    (atom f g).cost = g.size + (∑ c, (f c).size) + 2 := by
  rw [cost,mass_eq]

theorem positive (a : Block I) : 0 < a.cost := by
  cases a <;> exact Nat.succ_pos _

end Block
end DyadicRank.StoredBuild
