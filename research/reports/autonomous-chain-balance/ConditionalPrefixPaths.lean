import Lean

namespace ConditionalPrefixPaths

/-- Mixed-endpoint and filter size factors cancel when replacing one
minimal prefix element by a maximal one. All quantities are exact naturals. -/
theorem endpoint_factors_cancel
    (p a b c A B C : Nat)
    (h1 : p*a*C ≤ (p-1)*c*A)
    (h2 : (p-1)*c*B ≤ p*b*C)
    (hp : 0 < p) (hc : 0 < C) :
    a*B ≤ b*A := by
  have h : p*C*(a*B) ≤ p*C*(b*A) := calc
    p*C*(a*B) = (p*a*C)*B := by ac_rfl
    _ ≤ ((p-1)*c*A)*B := Nat.mul_le_mul_right B h1
    _ = ((p-1)*c*B)*A := by ac_rfl
    _ ≤ (p*b*C)*A := Nat.mul_le_mul_right A h2
    _ = p*C*(b*A) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h (Nat.mul_pos hp hc)

/-- Matching the common lower mass leaves exactly the same residual totals. -/
theorem residual_masses (total matched lowerLeft upperLeft : Nat)
    (hl : matched+lowerLeft=total) (hu : matched+upperLeft=total) :
    lowerLeft=upperLeft := by omega

/-- If two remaining rows have nonnegative integer masses, greedily
matching the smaller mass exhausts at least one row and conserves both. -/
theorem greedy_step (a b : Nat) :
    min a b + (a-min a b)=a ∧
    min a b + (b-min a b)=b ∧
    ((a-min a b)=0 ∨ (b-min a b)=0) := by omega

#print axioms endpoint_factors_cancel
#print axioms residual_masses
#print axioms greedy_step


/-- Exhaustive tiny permutation certificate for the exact-hit conditioning
obstruction. The chain is 0<1<2 and labels 3,4 are isolated. -/
def inserts (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y::ys => (x::y::ys) :: (inserts x ys).map (fun z => y::z)

def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x::xs => (perms xs).flatMap (inserts x)

def isU (x : Nat) : Bool := x == 2 || x == 3

def hitTwo (w : List Nat) : Bool :=
  !(isU (w.getD 0 99)) && isU (w.getD 1 99)

def fullHit : List (List Nat) :=
  (perms [0,1,2,3,4]).filter (fun w =>
    decide (w.idxOf 0 < w.idxOf 1 ∧ w.idxOf 1 < w.idxOf 2) && hitTwo w)

def deletedHit : List (List Nat) :=
  (perms [1,2,3,4]).filter (fun w =>
    decide (w.idxOf 1 < w.idxOf 2) && hitTwo w)

theorem exact_hit_counts :
    fullHit.length = 4 ∧ deletedHit.length = 5 ∧
    (fullHit.filter fun w => w.getD 0 99 == 4).length = 1 ∧
    (deletedHit.filter fun w => w.getD 0 99 == 4).length = 1 := by decide

theorem exact_hit_failure :
    (deletedHit.filter fun w => w.getD 0 99 == 4).length * fullHit.length <
    (fullHit.filter fun w => w.getD 0 99 == 4).length * deletedHit.length := by decide

#print axioms exact_hit_counts
#print axioms exact_hit_failure

end ConditionalPrefixPaths
