import Std.Tactic
namespace MixedSpectralBalance

def gridMasks : List Nat := [0,1,3,7,47,0,32,97]
def coreMasks : List Nat := [0,0,0,1,2,15]

def rows (p : List Nat) : Nat → List Nat → List Nat → List (List Nat)
  | 0, done, rem => if rem.isEmpty then [done] else []
  | k+1, done, rem =>
    rem.flatMap fun i =>
      if rem.all (fun j => !(p[i]!.testBit j)) then
        rows p k (done ++ [i]) (rem.filter (· != i))
      else []

def flag (a b first last : Nat) (w : List Nat) : Bool :=
  ((w.head? == some a) == (first == 1)) &&
  ((w.getLast? == some b) == (last == 1))

set_option maxRecDepth 2000 in
theorem grid_ports :
    ([(0,0),(0,1),(1,0),(1,1)] : List (Nat × Nat)).map
      (fun (i,j) => ((rows gridMasks 8 [] (List.range 8)).filter (flag 0 4 i j) |>.length)) = [6,14,14,20] := by decide

def step (s t a b : Int) : Int × Int :=
  (s*a+t*b, t*a+(s+t)*b)

def defect (v : Int × Int) : Int := v.1*v.1+v.1*v.2-v.2*v.2

theorem shared_defect (s t a b : Int) :
    defect (step s t a b) = (s*(s+t)-t*t) * defect (a,b) := by
  simp only [step, defect]
  grind

theorem commutes (s t u v a b : Int) :
    (step s t (step u v a b).1 (step u v a b).2) =
    (step u v (step s t a b).1 (step s t a b).2) := by
  simp only [step, Prod.mk.injEq]
  constructor <;> grind

theorem centered_comparison (a b c d : Int) :
    3*(27*b*d+7*a*d+12*b*c+3*a*c) -
      2*(42*b*d+15*a*d+12*b*c+3*a*c)
      = 3*(-b*d-3*a*d+4*b*c+a*c) := by grind

theorem primitive_trace_numerator :
    ((37 : Int)^2+2*19) % 19 = 1 := by decide

#print axioms grid_ports
#print axioms shared_defect
#print axioms commutes
#print axioms centered_comparison
#print axioms primitive_trace_numerator
end MixedSpectralBalance
