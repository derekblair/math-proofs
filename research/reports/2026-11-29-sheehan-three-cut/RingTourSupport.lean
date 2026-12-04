import Lean
namespace RingTourSupport

def edge (a b : Nat) : Bool :=
  ((List.range 5).any fun i =>
    [(i,(i+1)%5),(i,5+i),(5+i,5+(i+2)%5)].any fun (x,y) =>
      (a == x && b == y) || (a == y && b == x))

def search : Nat → Nat → List Nat → Bool
  | 0, u, _ => edge u 0
  | n+1, u, seen => (List.range 10).any fun v =>
      edge u v && !(seen.contains v) && search n v (v::seen)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem petersen_nonham_check : search 9 0 [0] = false := by decide

def loopCheck (xs : List Nat) : Bool :=
  (xs.zip ((xs.drop 1) ++ (xs.take 1))).all fun (a,b) => edge a b

def listsOnly (xs : List Nat) (p : Nat) : Bool :=
  ((List.range 10).filter (· != p)).all fun u => (xs.filter (· == u)).length == 1

def patches : List (Nat × List Nat) :=
  [(1,[0,4,3,2,7,9,6,8,5]),(4,[0,1,2,3,8,6,9,7,5]),(5,[0,1,2,7,9,6,8,3,4])]

theorem good_patches :
    patches.all (fun (p,xs) => loopCheck xs && listsOnly xs p && !(xs.contains p)) = true := by
  decide

theorem budget (groups repeats clean dirty assigned : Nat)
    (h : clean + dirty = groups) (ha : clean ≤ assigned) (hc : dirty + assigned ≤ repeats) :
    groups ≤ repeats := by omega

#print axioms petersen_nonham_check
#print axioms good_patches
#print axioms budget


def finiteCuts (mask : Nat) : Nat :=
  ((List.range 5).flatMap fun i => [(i,(i+1)%5),(i,5+i),(5+i,5+(i+2)%5)]).countP
    (fun (a,b) => mask.testBit a != mask.testBit b)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem petersen_min_cut :
  ((List.range 511).all fun mask => decide (3 ≤ finiteCuts (mask+1))) = true := by decide

#print axioms petersen_min_cut

end RingTourSupport
