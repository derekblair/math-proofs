import Std.Tactic

namespace AffineWord

def ext (p : List Nat) : Nat → List Nat → List Nat → List (List Nat)
  | 0, done, rem => if rem.isEmpty then [done] else []
  | k+1, done, rem =>
    rem.flatMap fun i =>
      if rem.all (fun j => !(p[i]!.testBit j)) then
        ext p k (done ++ [i]) (rem.filter (· != i))
      else []
def counts (p : List Nat) (a b : Nat) : List Nat :=
  let u := ext p p.length [] (List.range p.length)
  ([(false,false),(false,true),(true,false),(true,true)] : List (Bool × Bool)).map
    (fun (f,g) => (u.filter (fun w => ((w.head? == some a) == f)
      && ((w.getLast? == some b) == g))).length)

set_option maxRecDepth 3000 in
theorem actual_flags :
    counts [0,0,0,0,1,6,7] 0 5 = [176,68,80,40] ∧
    counts [0,0,0,1,3,3,15] 1 6 = [52,54,22,30] ∧
    counts [0,0,0,1,6,6,7] 0 3 = [104,36,60,12] ∧
    counts [0,0,0] 0 1 = [3,1,1,1] := by decide

structure Mat where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def tmul (m n : Mat) : Mat :=
  ⟨m.a*n.a+m.b*n.c,m.a*n.b+m.b*n.d,
   m.c*n.a+m.d*n.c,m.c*n.b+m.d*n.d⟩
def eigen (m : Mat) : Int × Int := (2*m.a+m.b,2*m.c+m.d)
def A : Mat := ⟨244,312,120,160⟩
def B : Mat := ⟨106,160,52,82⟩
def C : Mat := ⟨140,176,72,84⟩
theorem genuine_noncommuting :
  eigen A=(800,400) ∧ eigen B=(372,186) ∧ eigen C=(456,228) ∧ tmul A C ≠ tmul C A := by decide

theorem backward_cut (n x c t : Int) :
    n * x + c - t = n*x - (t-c) := by omega

theorem odd_pullback (p j h : Int) :
    15*(2*p+1)-j*(2*h) = 2*(15*p+7-j*h)+1 := by grind

#print axioms actual_flags
#print axioms genuine_noncommuting
#print axioms backward_cut
#print axioms odd_pullback
end AffineWord
