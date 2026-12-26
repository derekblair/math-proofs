import Lean
namespace WindowDeletionBarriers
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

def midEdges : List (Nat × Nat) := [(0,2),(1,3),(2,4),(0,5),(3,6)]

def midCount (rx rz : Nat) : Nat :=
  ((perms [0,1,2,3,4,5,6]).filter (fun w =>
    valid midEdges w && decide (pos w 4 = 4) &&
    decide (pos w 2 = rx) && decide (pos w 6 = rz))).length

theorem conditional_counts :
    midCount 2 6 = 1 ∧ midCount 2 7 = 3 ∧
    midCount 3 6 = 2 ∧ midCount 3 7 = 5 := by decide

theorem conditional_middle_CPC_fails :
    midCount 2 6 * midCount 3 7 < midCount 3 6 * midCount 2 7 := by
  obtain ⟨a,b,c,d⟩ := conditional_counts
  simp [a,b,c,d]

def gapCount (k l : Nat) : Nat :=
  ((perms [0,1,2,3,4,5,6]).filter (fun w =>
    valid midEdges w && decide (pos w 2 + k = pos w 4) &&
    decide (pos w 4 + l = pos w 6))).length
theorem unconditioned_counts :
    gapCount 1 2 = 8 ∧ gapCount 1 3 = 6 ∧
    gapCount 2 2 = 6 ∧ gapCount 2 3 = 3 := by decide
theorem no_unconditional_violation :
    gapCount 1 2 * gapCount 2 3 ≤ gapCount 2 2 * gapCount 1 3 := by
  obtain ⟨a,b,c,d⟩ := unconditioned_counts
  simp [a,b,c,d]

def lateA := (perms [0,1,2]).filter
  (fun w => decide (2 ≤ pos w 0) && decide (pos w 1 ≤ 2))
def lateB := perms [1,2]
theorem late_release_counts :
    lateA.length = 3 ∧ (lateA.filter (fun w => decide (pos w 1=1))).length=2 ∧
    lateB.length = 2 ∧ (lateB.filter (fun w => decide (pos w 1=1))).length=1 := by decide

def nonminimalA := (perms [0,1,2]).filter (valid [(0,1)])
def nonminimalB := perms [0,2]
theorem nonminimal_counts :
    nonminimalA.length=3 ∧ (nonminimalA.filter (fun w => decide (pos w 0=1))).length=2 ∧
    nonminimalB.length=2 ∧ (nonminimalB.filter (fun w => decide (pos w 0=1))).length=1 := by decide

theorem common_failure : 1 * 3 < 2 * 2 := by decide
#print axioms conditional_counts
#print axioms conditional_middle_CPC_fails
#print axioms unconditioned_counts
#print axioms no_unconditional_violation
#print axioms late_release_counts
#print axioms nonminimal_counts
#print axioms common_failure
end WindowDeletionBarriers
