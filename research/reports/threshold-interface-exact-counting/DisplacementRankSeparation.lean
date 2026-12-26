namespace DisplacementRankSeparation

def n : Nat := 8
def vs : List Nat := List.range n
def u (x : Nat) : Int := if x % 2 = 0 then 1 else -1
def swap (x : Nat) : Nat := if x % 2 = 0 then x+1 else x-1
def p (x y : Nat) : Int := if y=swap x then 1 else 0
def F (x y : Nat) : Int := 3*u x*u y+4*p x y
def R (x y : Nat) : Int := u x*u y+4*p x y
def bg (x y : Nat) : Int := (Int.ofNat x-Int.ofNat y)*(3*u x*u y)
def T (x y : Nat) : Int := (Int.ofNat x-Int.ofNat y)*F x y
def pairs : List (Nat × Nat) := vs.flatMap fun x => vs.map fun y => (x,y)
def inner (A B : Nat → Nat → Int) (x y : Nat) : Int :=
  (vs.map fun z => A x z * B z y).sum
def inverseNumerator (k : Int) (x y : Nat) : Int :=
  (4-k*Int.ofNat n)*p x y-k*u x*u y
def unit (x y : Nat) : Int := if x=y then 1 else 0
def reciprocalNumerator : Bool :=
  pairs.all fun (x,y) => F x y * R x y == 3
def originalInverseChecked : Bool :=
  pairs.all fun (x,y) => inner F (inverseNumerator 3) x y == (-80)*unit x y
def reciprocalInverseChecked : Bool :=
  pairs.all fun (x,y) => inner R (inverseNumerator 1) x y == (-16)*unit x y
def monomialMod3 : Bool :=
  pairs.all fun (x,y) => ((T x y) % 3 != 0) == (p x y == 1)
def actualCount : Nat := (pairs.filter fun (x,y) => F x y > 0).length
def errorCount : Nat := (pairs.filter fun (x,y) => (F x y > 0) != (3*u x*u y > 0)).length
def residualSq : Int := (pairs.map fun (x,y) => (T x y - bg x y)^2).sum

theorem reciprocal_checked : pairs.map (fun (x,y) => F x y * R x y) = List.replicate 64 3 := by decide
theorem score_inverse_checked : pairs.map (fun (x,y) => inner F (inverseNumerator 3) x y - (-80)*unit x y) = List.replicate 64 0 := by decide
theorem reciprocal_inverse_checked : pairs.map (fun (x,y) => inner R (inverseNumerator 1) x y - (-16)*unit x y) = List.replicate 64 0 := by decide
theorem displacement_permutation_checked : pairs.map (fun (x,y) => T x y % 3) = pairs.map (fun (x,y) => if y=swap x then (if x%2=0 then 2 else 1) else 0) := by decide
theorem literal_count_checked : actualCount = 40 := by decide
theorem eight_repairs_checked : errorCount = 8 := by decide
theorem tail_bound_checked : residualSq = 128 := by decide

#print axioms reciprocal_checked
#print axioms score_inverse_checked
#print axioms reciprocal_inverse_checked
#print axioms displacement_permutation_checked
#print axioms literal_count_checked
#print axioms eight_repairs_checked
#print axioms tail_bound_checked
end DisplacementRankSeparation
