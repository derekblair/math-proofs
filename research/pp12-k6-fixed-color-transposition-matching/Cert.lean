import Lean
namespace PP12InvolutionSix

def spans : List Nat → List Nat
 | [] => [0]
 | a::as => (spans as) ++ (spans as).map (Nat.xor a)
def noKernel (G H : List Nat) : Bool :=
 (spans H).all fun x => x==0 || !((spans G).contains x)
def allowedLoops :=
 (List.range 7).flatMap fun x =>
 (List.range 7).flatMap fun y =>
 (List.range 7).filterMap fun z =>
  if x≥y && y≥z && x%2==0 && y%2==0 && z%2==0 && x+y+z==6
  then some (x,y,z) else none
theorem loopProfiles : allowedLoops = [(2,2,2),(4,2,0),(6,0,0)] := by decide
def G : List Nat := [481, 3618, 12868, 21640, 26896]
def swaps : List (List Nat) := [[6145, 8322, 16420, 776, 1104],[6145],[]]
set_option maxRecDepth 10000 in
theorem exactGaugeIntersection : (swaps.all (noKernel G)) = true := by decide
theorem classArithmetic :
  2^(15-5-5)=32 ∧ 2^(15-5-1)=512 ∧ 2^(15-5)=1024 ∧ 32<120 := by decide
#print axioms PP12InvolutionSix.loopProfiles
#print axioms PP12InvolutionSix.exactGaugeIntersection
#print axioms PP12InvolutionSix.classArithmetic
end PP12InvolutionSix
