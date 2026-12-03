import Mathproofs.Combinatorics.NonregularThetaUniversalSeven

namespace Mathproofs.NonregularThetaHighSeven
open Mathproofs.NonregularThetaCubic Mathproofs.NonregularThetaMixed Mathproofs.NonregularThetaUniversalSeven
set_option maxHeartbeats 0
set_option maxRecDepth 16384

def horizontalLow (l m : Int) (c : Nat) (h : Phase) : Bool :=
  let (x,y,z,_) := h
  let k := if l == 1 then x else y
  x == k*l%7 && y == k*m%7 && z == k*Int.ofNat c%7

def separates (A B l m : Int) (t c z : Nat) (u : Phase) (P Q : Pos) : Bool :=
  if P.1 != Q.1 then true
  else
    let (a,b,c0) := P.2.2
    let (d,e,f) := Q.2.2
    let x := d-a
    let y := e-b
    let k := f-c0-x*b
    let h := mul 7 A B Q.2.1 (inv P.2.1)
    let v := mul 7 A B (mul 7 A B (inv u) h) u
    if x != 0 || y != 0 then
      (x%7 != 0 || y%7 != 0) &&
      ((x*m-y*l)%7 != 0 ||
       (x*m-y*l == 0 &&
         (if t == 1 then !(horizontalLow l m c v) else !(inside 7 l m t c z v))))
    else
      if k != 0 then k%7 != 0 && (t == 1 || !(inside 7 l m t c z v))
      else h.1 == 0 && h.2.1 == 0 && h.2.2.1 == 0 && h.2.2.2 != 0

def highDistinct (test : Pos → Pos → Bool) : List Pos → Bool
  | [] => true
  | p::r => r.all (test p) && highDistinct test r

def highCheck (A B l m : Int) (words : List (List Nat)) (r : MixedCase) : Bool :=
  let ((t,c,z),u,i) := r
  let w := words[i]!
  let n := w.length
  let suffix := w.drop 1 ++ [w[0]!]
  let P := mixedLift 7 A B w[0]! idPhase (0,0,0) suffix
  let (g,r0) := P[n]!.2
  (n == 4 || n == 8 || n == 16 || n == 32 || n == 64 || n == 128 || n == 256) &&
    P.length == n+1 && g == idPhase && r0 == (0,0,0) &&
    (match collect w[0]! (0,0,0,0,0) suffix with
     | none => false
     | some (x,y,r,s,t0) => x == 0 && y == 0 && r == 0 && s == 0 && t0 == 0) &&
    highDistinct (separates A B l m t c z u) (P.take n)

end Mathproofs.NonregularThetaHighSeven
