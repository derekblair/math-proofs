import Lean

namespace LowCutSignedMass

def char (x y : Nat) : Int :=
  let z := x &&& y
  if xor (xor (z.testBit 0) (z.testBit 1)) (z.testBit 2) then -1 else 1

def walsh3 (v : Nat → Int) (y : Nat) : Int :=
  ((List.range 8).map (fun x => char x y * v x)).sum

def normal (m x : Nat) : Int :=
  if x == 3 then if m.testBit 0 then -1 else 1
  else if x == 5 then if m.testBit 1 then -1 else 1
  else if x == 6 then if m.testBit 2 then -1 else 1
  else if x == 7 then if m.testBit 3 then -1 else 1
  else 1

def ctr (m y : Nat) : Int := (walsh3 (normal m) y + 1) % 3 - 1

def flatSpectrum (m : Nat) : List Int :=
  (List.range 8).map (fun x => 16 * walsh3 (ctr m) x)

abbrev State := Int × Int × Int

def valves (a : Int) (k : Nat) : List State :=
  (List.range (k+1)).flatMap fun (i : Nat) =>
    let t : Int := 2 * (i : Int) - (k : Int)
    if (a+t-2)%4 != 0 then [] else
      ([-1,1] : List Int).filterMap fun s =>
        if ([6,-2,-10,-18] : List Int).contains (s*(a-3*t)) then
          some (t*t,a*t,s*t)
        else none

def step (k : Nat) (states : List State) (a : Int) : List State :=
  (states.flatMap fun v =>
    (valves a k).filterMap fun w =>
      let e := v.1+w.1
      if e <= (128 : Int)*k then some (e,v.2.1+w.2.1,v.2.2+w.2.2) else none).eraseDups

def hasPin (out k : Nat) (A : List Int) : Bool :=
  let xs := A.foldl (step k) [(0,0,0)]
  xs.any fun v =>
    let t : Int := 128*(k : Int)
    let qn := t - v.2.1
    let cn := t - v.1 - 4*(out : Int)
    let q := qn/128
    let c := cn/32
    let b := v.2.2 - 2*(out : Int) + 8*c
    decide (qn%128 = 0 ∧ cn%32 = 0 ∧ 0 ≤ q ∧ q ≤ (min k (12-k) : Int) ∧
      0 ≤ c ∧ c ≤ (out : Int) ∧ 0 ≤ b ∧ b ≤ 16*(k : Int) ∧ b%16 = 0)

def flatChecks : Bool :=
  (List.range 16).all fun m => (List.range 13).all fun k =>
    if k%2 == 0 then !(hasPin 120 k (flatSpectrum m)) else true

def nineSpectra : List (List Int) :=
  [[-48,-32,-16,-16,-16,-16,-16,-16,0,0,0,0,0,0,16,32],
   [-48,-16,-16,-16,-16,0,0,0,0,0,0,16,16,16,32,32],
   [-32,-16,-16,-16,-16,-16,0,0,0,0,0,0,16,16,32,48],
   [-16,-16,-16,0,0,0,0,0,0,16,16,16,16,32,32,48]]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 3000000 in
theorem flatArithmetic : flatChecks = true := by decide

set_option maxRecDepth 2048 in
set_option maxHeartbeats 3000000 in
theorem nineArithmetic : nineSpectra.all (fun A => !(hasPin 112 12 A)) = true := by decide

theorem pin_nonnegative (v w : Int) (h : w = 0 ∨ w = 16*v) : 0 ≤ v*w := by
  rcases h with h | h
  · simp [h]
  · rw [h]
    have hs : 0 ≤ v*v := by
      by_cases hp : 0 ≤ v
      · exact Int.mul_nonneg hp hp
      · have hn : v ≤ 0 := by omega
        exact Int.mul_nonneg_of_nonpos_of_nonpos hn hn
    rw [Int.mul_left_comm]
    exact Int.mul_nonneg (by decide) hs

end LowCutSignedMass

#print axioms LowCutSignedMass.flatArithmetic
#print axioms LowCutSignedMass.nineArithmetic
#print axioms LowCutSignedMass.pin_nonnegative
