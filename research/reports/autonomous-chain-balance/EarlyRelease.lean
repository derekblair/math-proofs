import Std
namespace EarlyRelease

-- R=2797/1000; 1+((R+2)/(2(R+1)))^2 > R/2.
theorem separator_R :
    (2000 : Int)*(7594^2 + 4797^2) > 2797*7594^2 := by decide

-- At Q=1000/2797, B=2797/2000 the rational bound
-- ((3/2-4Q)(2+B)+1/2-Q)/(9/2+3B) exceeds 437/10000.
theorem release_cut :
    (10000 : Int)*((3*2797-8000)*(4000+2797)+(2797-2000)*2000)
       > 437*2797*(9000+3*2797) * 2 := by decide

def chamber : List (List Nat) :=
  [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
def cdf (v : List Nat) (e : List Nat → Bool) : Nat :=
  ((chamber.zip v).filter fun (p,_) => e p).foldl (fun a (_,w) => a+w) 0
def before (p : List Nat) (i j : Nat) : Bool := (p.idxOf i) < (p.idxOf j)
def shepp (v : List Nat) (i j k : Nat) (front : Bool) : Bool :=
  cdf v (fun p => (before p i j == front) && (before p i k == front)) * 1000
    > cdf v (fun p => before p i j == front) * cdf v (fun p => before p i k == front)
def upper := [7,302,237,171,247,36]
def lower := [66,397,192,43,233,69]
theorem relaxed_shepp :
    ([upper,lower].all fun v => ([0,1,2].all fun i =>
      [true,false].all fun b => shepp v i ((i+1)%3) ((i+2)%3) b)) = true := by decide

def denominator : Nat := 1000000+309*1463
def fails : List Nat :=
   [denominator-1000000, 454*1000, 444*1000, 345*1309, 304*1309,
      415*1000+1463*7, 301*1309+309*66]
theorem relaxed_margins : (fails.all fun n => 3*n < denominator) = true := by decide
theorem relaxed_head_bounds :
    10000*309 > (2877 : Nat)*1000 ∧ 10000*463 > (2877 : Nat)*1000 := by decide

#print axioms separator_R
#print axioms release_cut
#print axioms relaxed_shepp
#print axioms relaxed_margins
#print axioms relaxed_head_bounds
end EarlyRelease
