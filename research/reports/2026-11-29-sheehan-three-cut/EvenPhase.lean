import Lean

namespace SheehanEvenPhase

abbrev V := Nat
def hcycle : List V := [10,8,2,3,9,4,0,7,11,5,1,6]
def complement : List (List V) := [[0,1,2],[3,4,5,6,7,8],[9,10,11]]

def ring (xs : List V) : List (V × V) :=
  xs.zip (xs.drop 1 ++ xs.take 1)

def sameEdge (a b : V × V) : Bool := a == b || (a.1 == b.2 && a.2 == b.1)

def dropEdges (phase : Bool) : List (V × V) :=
  [(0,2),(9,10)] ++ (if phase then [(4,5),(6,7),(8,3)] else [(3,4),(5,6),(7,8)])

def allowed (phase : Bool) (u v : V) : Bool :=
  (ring hcycle ++ (complement.flatMap ring).filter
    (fun e => !(dropEdges phase).any (sameEdge e))).any (sameEdge (u,v))

def search (phase : Bool) (a b : V) (rev : List V) (todo : List V) : Nat → List (List V)
  | 0 => if todo.isEmpty && a == b then [rev.reverse] else []
  | fuel+1 => if a == b then [] else
      (todo.filter (allowed phase a)).flatMap
        (fun v => search phase v b (v::rev) (todo.filter (· != v)) fuel)

def witnessPaths (phase : Bool) : List (List V) :=
  search phase 5 11 [5,1] ((List.range 12).filter (fun i => i != 1 && i != 5)) 10

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem phase_false :
    witnessPaths false = [[1,5,4,0,7,6,10,8,2,3,9,11]] := by decide +kernel
theorem phase_true :
    witnessPaths true = [[1,5,6,10,8,2,3,9,4,0,7,11]] := by decide +kernel

theorem no_common_witness :
    ¬ ∃ p, p ∈ witnessPaths false ∧ p ∈ witnessPaths true := by
  rw [phase_false,phase_true]
  rintro ⟨p, hp, hq⟩
  have e := (List.mem_singleton.mp hp).symm.trans (List.mem_singleton.mp hq)
  exact (by decide : [1,5,4,0,7,6,10,8,2,3,9,11] ≠ [1,5,6,10,8,2,3,9,4,0,7,11]) e

#print axioms phase_false
#print axioms phase_true
#print axioms no_common_witness
end SheehanEvenPhase
