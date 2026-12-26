import Lean
namespace CutTenHighSupport

def m16 : Nat := 65535
def cm : Array Nat := #[0,43690,52428,26214,61680,23130,15420,38550,65280,21930,13260,39270,4080,42330,49980,27030]
def count16 (a : Nat) : Nat := ((List.range 16).filter fun i => a.testBit i).length
def ch (i y : Nat) : Int := if (cm[i % 16]!).testBit y then -1 else 1
def value (a : Nat) (extra : Nat) (negative : Bool) (y : Nat) : Int :=
  1 + ((List.range a).map fun j => ch (2^j) y).sum +
      if negative then -(ch extra y) else ch extra y
def makeMask (f : Nat → Bool) : Nat := ((List.range 16).map fun y => if f y then 2^y else 0).sum
def profiles : List (Nat × Nat) :=
  ((List.range 16).filter fun x => count16 x >= 2).flatMap fun x =>
    [false,true].map fun e =>
      (makeMask (fun y => value 4 x e y % 3 != 0),
       makeMask (fun y => value 4 x e y % 3 == 2))
def qMasks : List Nat :=
  (List.range 16).flatMap fun i =>
  (List.range 16).flatMap fun j =>
  if i == 0 || j <= i then [] else
    (List.range 16).flatMap fun k =>
      if k == 0 || k == i || k == j || k == (i ^^^ j) then [] else
        let b := (cm[i]! &&& cm[j]!) ^^^ cm[k]!
        [b, b ^^^ m16]
def ok (en : Nat × Nat) (b : Nat) : Bool :=
  if count16 en.1 != 9 || (b &&& en.1) != b then true
  else (List.range 16).all (fun j =>
    let z := count16 (b &&& (cm[j]! ^^^ en.2))
    z != 2 && z != 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem noSizeTwoPhaseSection :
    (profiles.all fun en => qMasks.all (ok en)) = true := by decide
#print axioms noSizeTwoPhaseSection
end CutTenHighSupport
