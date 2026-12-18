import Lean

namespace RankSixPolarZeroWitness

def points : List Nat := [4,5,7,8,10,11,12,13,14,23,31,40,44,55,59,82,90,98,102,115,127,145,153,160,164,178,190,208,216,226,230,242,254]
def chi (x y : Nat) : Int :=
  if (List.range 8).foldl (fun s j => s != (x.testBit j && y.testBit j)) false
  then -1 else 1
def walsh (y : Nat) : Int := (points.map (fun x => chi x y)).sum
def nonzero : List Nat := (List.range 255).map (· + 1)
def walshValues : List Int := nonzero.map walsh
def minima : List Nat := nonzero.filter (fun y => walsh y == 9)
def basis : List Nat := [1,17,18,34,64,128]
def basisSpan : List Nat := basis.foldl (fun xs b => xs ++ xs.map (Nat.xor b)) [0]
def maskSpace : List Nat := (List.range 256).filter (fun y => Nat.land y 12 == 0)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem walshCertificate :
    points.eraseDups.length = 33 ∧
    points.all (fun x => decide (0 < x ∧ x < 256)) = true ∧
    points.foldl Nat.xor 0 = 0 ∧
    walshValues.all (fun w => decide (-7 ≤ w ∧ w ≤ 9)) = true ∧
    walshValues.count (-7) = 66 ∧ walshValues.count (-3) = 48 ∧
    walshValues.count 1 = 63 ∧ walshValues.count 5 = 48 ∧
    walshValues.count 9 = 30 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem spanAndDigitCertificate :
    basis.all (fun y => minima.contains y) = true ∧
    basisSpan.eraseDups.length = 64 ∧
    basisSpan.all (fun y => maskSpace.contains y) = true ∧
    maskSpace.length = 64 ∧
    minima.all (fun y => maskSpace.contains y) = true ∧
    maskSpace.all (fun y => decide ((33 - walsh y) % 8 = 0)) = true := by decide

#print axioms walshCertificate
#print axioms spanAndDigitCertificate

end RankSixPolarZeroWitness
