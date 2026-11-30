import Std
namespace GGGeometry
def labels := List.range 6
def mask (s : List Nat) : Nat := s.foldl (fun a i => a ||| (1 <<< i)) 0
def triple (p : Nat) := (labels.filter p.testBit).length == 3
def cases : List (Nat × Nat) :=
  labels.flatMap fun o => (List.range 64).filterMap fun t =>
    if triple t && t.testBit o then some (o,t) else none
def perm (p : List Nat) (a : Nat) := mask ((labels.filter a.testBit).map fun i => p[i]!)
def tailPerms : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5],
   [0, 1, 2, 3, 5, 4],
   [0, 1, 2, 4, 3, 5],
   [0, 1, 2, 4, 5, 3],
   [0, 1, 2, 5, 3, 4],
   [0, 1, 2, 5, 4, 3],
   [0, 2, 1, 3, 4, 5],
   [0, 2, 1, 3, 5, 4],
   [0, 2, 1, 4, 3, 5],
   [0, 2, 1, 4, 5, 3],
   [0, 2, 1, 5, 3, 4],
   [0, 2, 1, 5, 4, 3]]
def reps : List (Nat × Nat) := [(0,7),(0,11),(0,25),(1,7),(1,11),(1,14),(1,26),(3,11),(3,14),(3,25),(3,26),(3,56)]
theorem count : cases.length = 60 := by decide
theorem exhaustive : cases.all (fun (o,t) =>
    tailPerms.any (fun p => reps.contains (p[o]!,perm p t))) = true := by decide
theorem disjoint : tailPerms.all (fun p => reps.all (fun (o,t) =>
    reps.all fun (j,s) => if o == j && t == s then true else (p[o]!,perm p t) != (j,s))) = true := by decide
def quotientReps : List (Nat × Nat) :=
  [(0,7),(0,11),(0,25),(1,7),(1,11),(1,14),(1,26),(3,14),(3,26),(3,56)]
def swaps : List ((Nat × Nat) × List Nat) :=
  [((3,11),[1,2,3,0,4,5]),((3,25),[1,3,4,0,2,5])]
theorem ten_unoriented :
    reps.all (fun a => quotientReps.contains a || swaps.any
        (fun u => u.1 == a && u.2[a.1]! == 0 && perm u.2 a.2 == 7 &&
          quotientReps.contains (u.2[0]!,perm u.2 7))) = true := by decide
theorem swaps_permutations :
    swaps.all (fun u => (List.range 6).all (fun i => u.2.contains i)) = true := by decide
def swapMap : List ((Nat × Nat) × (Nat × Nat) × List Nat) :=
  [((0,7),(0,7),[0,1,2,3,4,5]),((0,11),(0,11),[0,1,3,2,4,5]),
   ((0,25),(0,25),[0,3,4,1,2,5]),((1,7),(1,7),[1,0,2,3,4,5]),
   ((1,11),(1,11),[1,0,3,2,4,5]),((1,14),(3,11),[3,0,1,2,4,5]),
   ((1,26),(3,25),[3,0,4,1,2,5]),((3,11),(1,14),[1,2,3,0,4,5]),
   ((3,14),(3,14),[3,1,2,0,4,5]),((3,25),(1,26),[1,3,4,0,2,5]),
   ((3,26),(3,26),[3,1,4,0,2,5]),((3,56),(3,56),[3,4,5,0,1,2])]
theorem swap_map_complete :
    reps.all (fun a => swapMap.any (fun (b,_,_) => a == b)) = true := by decide
theorem swap_map_witness :
    swapMap.all (fun ((o,s),(j,t),p) =>
      p.length == 6 && (List.range 6).all (fun i => p.contains i) &&
      p[o]! == 0 && perm p s == 7 && p[0]! == j && perm p 7 == t) = true := by decide
theorem eight_fixed_swap :
    (swapMap.filter fun (a,b,_) => a == b).length = 8 := by decide
#print axioms swap_map_witness
#print axioms ten_unoriented
#print axioms exhaustive
end GGGeometry
