import Lean
namespace PP12InvolutionFive

def insertEvery (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y::ys => (x::y::ys) :: (insertEvery x ys).map (y::·)
def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x::xs => (perms xs).flatMap (insertEvery x)
def parity (m : Nat) : Nat :=
  ((List.range 5).filter m.testBit).length % 2
def firstFlipZero (m : Nat) : Bool := !m.testBit 0
def even (m : Nat) : Bool := parity m == 0

set_option maxRecDepth 10000 in
theorem blockPermutationCount : (perms (List.range 5)).length = 120 := by decide
theorem firstFlipRepCount : ((List.range 32).filter firstFlipZero).length = 16 := by decide
theorem parityRepCount : ((List.range 32).filter even).length = 16 := by decide
theorem twoQuotientTransversals :
 (List.range 32).all (fun m =>
   (firstFlipZero m != firstFlipZero (Nat.xor m 31)) &&
   (even m != even (Nat.xor m 31))) = true := by decide
theorem commuteLocalFlip :
 (List.range 2).all (fun t => (List.range 2).all (fun s =>
     Nat.xor (Nat.xor t 1) s == Nat.xor (Nat.xor t s) 1)) = true := by decide
theorem orbitCounts :
  120*16*2 = 3840 ∧
  5669*3840+7*768 = 21774336 ∧ 7*768*4 = 21504 ∧ 5669*3840 = 21768960 := by decide

#print axioms PP12InvolutionFive.blockPermutationCount
#print axioms PP12InvolutionFive.firstFlipRepCount
#print axioms PP12InvolutionFive.parityRepCount
#print axioms PP12InvolutionFive.twoQuotientTransversals
#print axioms PP12InvolutionFive.commuteLocalFlip
#print axioms PP12InvolutionFive.orbitCounts
end PP12InvolutionFive
