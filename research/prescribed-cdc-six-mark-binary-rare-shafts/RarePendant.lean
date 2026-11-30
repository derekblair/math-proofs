import Std.Tactic
namespace RareShaft
def menu : List Nat := [0,1,2,3]
def paint (h x : Nat) : Nat :=
  if h == 2 then ([0,2,1,3] : List Nat)[x]?.getD 0
  else ([0,3,2,1] : List Nat)[x]?.getD 0
def step (b : Bool) (mask : Nat) : Nat :=
  ([2,3] : List Nat).foldl (fun z h =>
    menu.foldl (fun acc x =>
      if Nat.testBit mask x then
        Nat.lor acc (Nat.shiftLeft 1 (Nat.xor (paint h x)
          (if b then Nat.xor 1 h else 0)))
      else acc) z) 0
theorem exact_states :
    [step false 12,step true 12,step false 14,step true 14,
     step false 13,step true 13,step false 15,step true 15]
      = [14,13,14,15,15,13,15,15] := by decide
#print axioms exact_states
end RareShaft
