import URMRosterMask
import URMMillScores

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
open KeyBits
open Sequential.Serial Sequential.Serial.Ribbon Sequential.Serial.Ribbon.Raw.Storage
open Sequential.Serial.Ribbon.Raw.Storage.Decision

/-- Outer mask, tested child's own enable, old rank and proposed rank.
These aligned record lists are the interface to the serial scans. -/
structure Slot where
  active : Bool
  own : Bool
  old : List Bool
  next : List Bool

def pairTest (x y : Slot) : Bool × ℕ :=
  let a := portCopy x.old
  let b := portCopy y.old
  let c := portCopy x.next
  let e := portCopy y.next
  let left := Mill.compareBits b.made a.made
  let right := Mill.compareBits (false::e.made) (false::c.made)
  let old := x.own && (y.own && left.1)
  (Bool.xor (Bool.xor right.1 old) true,
    a.extra+b.extra+c.extra+e.extra+left.2+right.2+4+4)

def pairFee (w d : ℕ) := 59*(w+d)+49

def side (xs : List Slot) :=
  fold Slot.active (fun x => fold Slot.active (pairTest x) xs) xs

def sideFee (l w d : ℕ) := l*(l*(pairFee w d+13)+2+13)+2

variable {b n m q d : ℕ} (a : Fin b → Bool) (p : Canon.Pins b n m)
    (w : Token b m → Bus d)

def slot (i : Token b m) : Slot :=
  ⟨live a i,live (fun k => p.1 k 0) i,List.ofFn (Canon.rankBus p i),List.ofFn (w i)⟩

theorem low (x : Bus d) :
    false :: List.ofFn x = List.ofFn (Fin.cases false x : Bus (d+1)) := by
  rw [List.ofFn_succ]
  simp only [Fin.cases_zero,Fin.cases_succ]

theorem pairTest_eq (i j : Token b m) :
    pairTest (slot a p w i) (slot a p w j) =
      ((paddedPair p w i j).value,pairFee (fieldWidth b n m) d) := by
  have old := Mill.compareBits_eq (n := Nat.log 2 (max (7*b+1) (b+n+m+1)))
    (Canon.rankBus p j) (Canon.rankBus p i)
  simp only [pairTest,slot,portCopy_eq,duplicate_eq,List.length_ofFn,low,
    old,fieldWidth,Mill.compareBits_eq,paddedPair,Canon.ordered,forkFee,pairFee]
  congr 1 <;> omega

theorem side_eq (u : Fin m → Fin q) (z : Fin (b+q) → Bus d) :
    side ((positions b m).map (slot a p (sideWords u z))) =
      ((paddedSide a p u z).value,sideFee (b+m) (fieldWidth b n m) d) := by
  unfold side paddedSide sideFee
  apply Roster.masked
  · intro i; rfl
  · intro i
    exact Roster.masked _ _ a _ _ _ (fun _ => rfl) (pairTest_eq a p (sideWords u z) i)

theorem side_le (l w d : ℕ) : sideFee l w d ≤ 16*sideCost l w d + 2 := by
  unfold sideFee pairFee sideCost
  rw [mul_left_comm 16 l]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  rw [Nat.mul_add 16, Nat.mul_add 16, mul_left_comm 16 l]
  have h := Nat.mul_le_mul_left l
    (show 59*(w+d)+49+13 ≤ 16*(6*(d+1)+(6*w+2)+2+2+1) by omega)
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.low
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.pairTest_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.side_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.side_le
