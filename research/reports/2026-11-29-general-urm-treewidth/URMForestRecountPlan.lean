import URMForestRecountUnary

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck
open URMChoice
variable {b : ℕ} {R : Type} [CommRing R]

def recountJoin (R : Type) [CommRing R] (u v : State b) : Rows (State b) R :=
  (joinCodes u.2.2 v.2.2).filterMap fun i => recount u.2.2 v.2.2 i R

theorem join_function (R : Type) [CommRing R] :
    recountJoin (b := b) R = Program.join (R := R) := by
  funext u v
  exact recount_join R u v

/-- Recompute every projection sign without reading the trial's sign
field. Leaf and introduction carry no projection. This specification
still uses the trial circuits to decide success and produce the row. -/
def recountPlan (X : R) : Program.Tree b → Plan (State b) R
  | .empty => .leaf [(Program.key (Program.initial b),0,1)]
  | .add x t => .unary (Program.introduce x) (recountPlan X t)
  | .drop x t => .unary (recountForget R x) (recountPlan X t)
  | .edge x y req allow w t => .unary (recountEdge X x y req allow w) (recountPlan X t)
  | .join l r => .join (recountJoin R) (recountPlan X l) (recountPlan X r)

theorem recount_plan (X : R) (t : Program.Tree b) :
    recountPlan X t = Program.compile X t := by
  induction t with
  | empty => rfl
  | add x t ih => rw [recountPlan,Program.compile,ih]
  | drop x t ih => rw [recountPlan,Program.compile,recount_forget,ih]
  | edge x y req allow w t ih => rw [recountPlan,Program.compile,recount_edge,ih]
  | join l r hl hr => rw [recountPlan,Program.compile,join_function,hl,hr]

/-- Equality before and after collection also covers a present row
whose mass vanishes. There is no noncancellation hypothesis. -/
theorem recount_lists (X : R) (t : Program.Tree b) :
    histories (recountPlan X t) = histories (Program.compile X t) ∧
    table (recountPlan X t) = table (Program.compile X t) := by
  rw [recount_plan]
  exact ⟨rfl,rfl⟩

def recountSolve (X : R) (t : Program.Tree b) :=
  URMChoice.eval (URMChoice.probe (Program.key (Program.initial b))) (table (recountPlan X t))

theorem recount_solve (X : R) (t : Program.Tree b) :
    recountSolve X t = Program.solve X t := by
  rw [recountSolve,Program.solve_eval,recount_plan]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck.join_function
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck.recount_plan
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck.recount_lists
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck.recount_solve
