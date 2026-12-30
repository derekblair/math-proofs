import MathProofs.DyadicRank.StoredPulseCost

/-! The controller emits the same two local slot numbers on every
return. The width used to type these two numbers need not be computed
from the sizes of any pending programs. -/
noncomputable section
namespace DyadicRank.StoredChoice
open StoredJet (Program Site)
open StoredPulse (Event gates scan step place Live)
open StoredBuild.Block (moveGate)
open Tape.Formula (slot)
variable {n p k t : ℕ}

def addTail (n p u : ℕ) : List (Event n p) :=
  let i := slot (Site n p) (u+1) 0
  let j := slot (Site n p) (u+1) 1
  gates [(i,.add i j)]

def negTail (n p u : ℕ) : List (Event n p) :=
  let i := slot (Site n p) (u+1) 0
  let j := slot (Site n p) (u+1) 1
  gates [(j,.const (-1)),(i,.mul i j)]

theorem addTail_eq (n p u A : ℕ) (z : Live k t) :
    scan k A (addTail n p 0) z = scan k A (addTail n p u) z := by
  obtain ⟨x,y⟩ := z
  simp only [addTail,gates,List.map_cons,List.map_nil,scan,step,place,slot,moveGate,
    Nat.zero_mod,Nat.mod_eq_of_lt (show 1 < u+1+1 by omega),
    Nat.mod_eq_of_lt (show 1 < 0+1+1 by decide)]

theorem negTail_eq (n p u A : ℕ) (z : Live k t) :
    scan k A (negTail n p 0) z = scan k A (negTail n p u) z := by
  obtain ⟨x,y⟩ := z
  simp only [negTail,gates,List.map_cons,List.map_nil,scan,step,place,slot,moveGate,
    Nat.zero_mod,Nat.mod_eq_of_lt (show 1 < u+1+1 by omega),
    Nat.mod_eq_of_lt (show 1 < 0+1+1 by decide)]

/-- A certificate for the emitted trace. The controller never reads this certificate. -/
inductive Emits : List (Event n p) → Program n p → Prop
  | leaf (P : Program n p) : Emits (gates P.code) P
  | plus {es fs : List (Event n p)} {P Q : Program n p} :
      Emits es P → Emits fs Q →
      Emits (es ++ [.up] ++ fs ++ [.down] ++ addTail n p 0) (StoredPad.plus P Q)
  | minus {es : List (Event n p)} {P : Program n p} :
      Emits es P → Emits (es ++ negTail n p 0) (StoredPad.minus P)

end DyadicRank.StoredChoice
