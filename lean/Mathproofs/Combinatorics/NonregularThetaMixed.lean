import Mathproofs.Combinatorics.NonregularThetaCubic

/-! Exact checks of the replacement cycle witnesses with mixed odd Sylows.
The graph-cover and group-theoretic deductions remain external. -/
namespace Mathproofs.NonregularThetaMixed
open Mathproofs.NonregularThetaCubic

set_option maxHeartbeats 0
set_option maxRecDepth 16384

abbrev Raw := Int × Int × Int
abbrev Pos := Nat × Phase × Raw
abbrev MixedCase := Scenario × Phase × Nat

def rawMul (u : Raw) (h : Phase) : Raw :=
  let (x,y,z) := u
  let (a,b,_,_) := h
  (x+a,y+b,z+x*b)

def mixedLift (p A B : Int) : Nat → Phase → Raw → List Nat → List Pos
  | a,g,x,[] => [(a,g,x)]
  | a,g,x,b::w =>
    match edges.find? (fun e => e.1 == (a,b)) with
    | none => []
    | some e => (a,g,x)::mixedLift p A B b (mul p A B g e.2) (rawMul x e.2) w

def distinguish (r s : Raw) : Bool :=
  r.1 == s.1 && r.2.1 == s.2.1 &&
    ((r.2.2-s.2.2).natAbs == 2 || (r.2.2-s.2.2).natAbs == 5)

def mixedDistinct (p A B : Int) (mode : Nat) (test : Phase → Bool) : List Pos → Bool
  | [] => true
  | (a,g,x)::tail =>
    tail.all (fun (b,h,y) =>
      a != b || !(test (mul p A B h (inv g))) || (mode == 2 && distinguish x y))
    && mixedDistinct p A B mode test tail

def mixedCheck (p A B l m : Int) (mode : Nat) (words : List (List Nat))
    (row : MixedCase) : Bool :=
  let ((t,c,z),shift,i) := row
  let w := words[i]!
  let n := w.length
  let test (h : Phase) := inside p l m t c z (if shift == idPhase then h else mul p A B (mul p A B (inv shift) h) shift)
  let P := mixedLift p A B w[0]! idPhase (0,0,0) (w.drop 1 ++ [w[0]!])
  let (g,raw) := P[n]!.2
  (n == 4 || n == 8 || n == 16 || n == 32 || n == 64 || n == 128) && P.length == n+1 &&
    test g && raw.1 == 0 && raw.2.1 == 0 && (mode == 0 || raw.2.2 == 0) &&
    mixedDistinct p A B mode test (P.take n)


end Mathproofs.NonregularThetaMixed
