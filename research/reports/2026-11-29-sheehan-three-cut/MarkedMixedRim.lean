import Std

namespace MarkedMixedRim

theorem weighted_products (X Y : List Nat) :
    (X.flatMap (fun x => Y.map (fun y => x*y))).sum = X.sum * Y.sum := by
  have scalar (a : Nat) (Z : List Nat) : (Z.map (fun z => a*z)).sum = a*Z.sum := by
    induction Z with
    | nil => simp
    | cons z Z ih => simp [ih, Nat.mul_add]
  induction X with
  | nil => simp
  | cons x X ih => simp [scalar, ih, Nat.add_mul]

theorem exterior_singleton_budget (m p c s : Nat)
    (h : 2*p+s=3*m) (hc : p+c=m) (ht : 2≤c) : m+4≤s := by omega

theorem component_size_bound (m c s a : Nat)
    (hs : s=m+2*c) (balance : 2*(a+2)≤s) :
    2*a+4 ≤ m+2*c := by omega

def bad : Array Nat := #[0,5,6,7,3,4,5,7,1,6,2,5,3,6,4,7,0,1,2,3,1,0,2,4]

def certainCuts (choice i : Nat) : Bool :=
  (i==choice) || (i==17) || (i==21)

def atFoot (choice i : Nat) : Bool × Bool :=
  (certainCuts choice ((i+23)%24), certainCuts choice i)

def visitFoot (choice i : Nat) : Bool :=
  let (a,b) := atFoot choice i
  !(a && b)

def visitCenter (choice c : Nat) : Bool :=
  (List.range 24).any (fun i =>
    let (a,b) := atFoot choice i
    bad[i]! == c && !(a==b))

def allSpokesCovered (choice : Nat) : Bool :=
  (List.range 24).all (fun i => visitFoot choice i || visitCenter choice bad[i]!)

theorem two_singleton_switch_fails :
    allSpokesCovered 16 = false ∧ allSpokesCovered 20 = false := by decide

theorem bad_is_cubic :
    (List.range 8).all (fun c => (bad.toList.filter (fun x => x == c)).length == 3) = true := by decide

#print axioms weighted_products
#print axioms exterior_singleton_budget
#print axioms two_singleton_switch_fails
#print axioms bad_is_cubic

end MarkedMixedRim