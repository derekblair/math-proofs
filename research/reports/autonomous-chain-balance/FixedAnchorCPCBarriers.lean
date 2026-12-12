import Lean
namespace FixedAnchorCPCBarriers
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def insertEverywhere (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | a :: as => (x :: a :: as) :: (insertEverywhere x as).map (a :: ·)
def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertEverywhere x)
def pos (w : List Nat) (x : Nat) : Nat := w.idxOf x + 1
def valid (edges : List (Nat × Nat)) (w : List Nat) : Bool :=
  edges.all (fun (a,b) => decide (pos w a < pos w b))

def tailFib (j : Nat) :=
  (perms [0,1,2,3,4]).filter (fun w =>
    valid [(1,3),(0,4),(3,4)] w &&
    decide (pos w 1=2) && decide (pos w 4=j))
theorem tail_fixed_anchor_counts :
  tailFib 4 = [[0,1,3,4,2]] ∧ (tailFib 5).length=4 ∧
  ((tailFib 5).filter (fun w => decide (pos w 0>3))).length=1 := by decide

def prefixFib (j : Nat) :=
  (perms [0,1,2,3,4,5,6]).filter (fun w =>
    valid [(1,3),(0,5),(3,5),(4,5),(5,6)] w &&
    decide (pos w 1=2) && decide (pos w 0=j) && decide (pos w 6=j+3))
theorem translated_pair_prefix_counts :
  (prefixFib 3).length=1 ∧ (prefixFib 4).length=5 ∧
  ((prefixFib 3).filter (fun w => decide (pos w 4<3))).length=1 ∧
  ((prefixFib 4).filter (fun w => decide (pos w 4<4))).length=4 := by decide

def swapEdges := [(1,2),(0,4),(3,5),(3,6),(2,7),(4,7)]
def swapFib (j l : Nat) :=
  (perms [0,1,2,3,4,5,6,7]).filter (fun w =>
    valid swapEdges w && decide (pos w 1=3) &&
    decide (pos w 6=j) && decide (pos w 4=j+l))
def leftCount (j : Nat) :=
  ((swapFib j 2).filter (fun w => decide (pos w 0 ≠ j+1))).length
theorem fixed_earlier_swap_counts :
  (swapFib 4 1).length=6 ∧ (swapFib 5 1).length=7 ∧
  (swapFib 4 2).length=7 ∧ (swapFib 5 2).length=6 ∧
  leftCount 4=6 ∧ leftCount 5=5 := by decide

theorem left_probability_reverses :
    leftCount 5 * (swapFib 4 2).length <
    leftCount 4 * (swapFib 5 2).length := by
  obtain ⟨a,b,c,d,e,f⟩ := fixed_earlier_swap_counts
  simp [c,d,e,f]

def endpointA := ((perms [0,1,2,3,4]).filter
  (fun w => valid [(1,4)] w && decide (pos w 1=4)))
def endpointB := ((perms [0,1,2,3,4,5]).filter
  (fun w => valid [(1,4)] w && decide (pos w 1=4)))
theorem fixed_rank_endpoint_counts :
    endpointA.length=6 ∧ endpointB.length=48 ∧
    (endpointA.filter (fun w => decide (pos w 0=5))).length=0 ∧
    (endpointB.filter (fun w => decide (pos w 0=6))).length=6 := by decide

#print axioms tail_fixed_anchor_counts
#print axioms translated_pair_prefix_counts
#print axioms fixed_earlier_swap_counts
#print axioms left_probability_reverses
#print axioms fixed_rank_endpoint_counts
end FixedAnchorCPCBarriers
