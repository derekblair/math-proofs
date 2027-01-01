import MathProofs.HasseJump.AnnotationSparseReport
import MathProofs.HasseJump.AnnotationRealized

/-! # A verifier on a supplied Boolean annotation

The type index only describes positions in the specification. The run
uses the two flag bits at each leaf and the Boolean matrices at unions.
-/

namespace HasseJump.Clique.Verifier.Sparse

inductive Input (K : Type) : Type → Type 1 where
  | empty : Input K Empty
  | leaf (i : Ports K) : Input K Unit
  | unary {V : Type} (f : K → K) (r : Panel K) (t : Input K V) : Input K V
  | fork {V W : Type} (p q : Panel K) (l : Input K V) (r : Input K W) : Input K (V ⊕ W)

namespace Input
variable {K V : Type}

def script : {X : Type} → Input K X → Script K X
  | _, .empty => .empty
  | _, .leaf i => .leaf i
  | _, .unary f r t => .unary f (request r) (script t)
  | _, .fork p q l r => .fork (request p) (request q) (script l) (script r)

variable [DecidableEq K] [Fintype K]

def run : {X : Type} → Input K X → Report K
  | _, .empty => blank K
  | _, .leaf i => atom i
  | _, .unary f r t => step f r (run t)
  | _, .fork p q l r => combine p q (run l) (run r)

theorem read_run (t : Input K V) : read t.run = Script.run t.script := by
  induction t with
  | empty => exact read_blank K
  | leaf i => exact read_atom i
  | unary f r t ih => rw [run,script,Script.run,read_step,ih]
  | fork p q l r il ir => rw [run,script,Script.run,read_combine,il,ir]

def check (t : Input K V) := pass t.run

theorem check_iff [Fintype V] (t : Input K V) :
    check t = true ↔ t.script.Legal ∧
      (∀ out x, slot out (t.script.graph.color x) = false) ∧ Realized t.script.graph := by
  rw [check,pass_iff,read_run,Script.pass_realized]

end Input
end HasseJump.Clique.Verifier.Sparse
