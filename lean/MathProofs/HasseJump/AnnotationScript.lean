import MathProofs.HasseJump.AnnotationPorts
import MathProofs.HasseJump.AnnotationRoot
import Mathlib.Data.Finite.Prod

/-! # Annotated expressions with anonymous vertices

Vertex types describe leaf positions. A union has the disjoint sum of the
two child types. Only the semantics mentions those positions. A unary step
adds presentation arcs on the old labels and then applies a relabelling.
-/

namespace HasseJump.Clique.Verifier

inductive Script (K : Type) : Type → Type 1 where
  | empty : Script K Empty
  | leaf (i : Ports K) : Script K Unit
  | unary {V : Type} (f : K → K) (r : K → K → Prop) (t : Script K V) : Script K V
  | fork {V W : Type} (p q : K → K → Prop) (l : Script K V) (r : Script K W) :
      Script K (V ⊕ W)

namespace Script

variable {K V W : Type}

def blank (K : Type) : Graph Empty (Ports K) := ⟨Empty.elim,fun _ _ _ => False⟩

def atom (i : Ports K) : Graph Unit (Ports K) := ⟨fun _ => i,fun _ _ _ => False⟩

def rename (f : K → K) (i : Ports K) : Ports K := (f i.1,i.2)

def add (r : K → K → Prop) (b : Bool) (i j : Ports K) : Prop :=
  b = false ∧ r i.1 j.1

noncomputable def graph : {X : Type} → Script K X → Graph X (Ports K)
  | _, .empty => blank K
  | _, .leaf i => atom i
  | _, .unary f r t => (graph t).rewrite (rename f) (add r)
  | _, .fork p q l r => Graph.splice p q (graph l) (graph r)

/-- Apply the capacity bound to the remaining flags in a completed node. -/
def Room (g : Graph V (Ports K)) : Prop :=
  ∀ out x y, (g.color x).1 = (g.color y).1 →
    slot out (g.color x) = true → slot out (g.color y) = true → x = y

/-- Each matrix records precisely the crossings between the two children. -/
def Recorded (p q : K → K → Prop) (g : Graph V (Ports K)) (h : Graph W (Ports K)) : Prop :=
  (∀ i j, p i j ↔ ∃ z, Fills g h (fun b x y =>
    (Graph.splice p q g h).edge b (.inl x) (.inr y)) i j z) ∧
  (∀ i j, q i j ↔ ∃ z, Fills h g (fun b y x =>
    (Graph.splice p q g h).edge b (.inr y) (.inl x)) i j z)

def Legal : {X : Type} → Script K X → Prop
  | _, .empty => True
  | _, .leaf _ => True
  | _, .unary f r t => Legal t ∧ Room ((graph t).rewrite (rename f) (add r))
  | _, .fork p q l r => Legal l ∧ Legal r ∧ Recorded p q (graph l) (graph r) ∧
      Room (Graph.splice p q (graph l) (graph r))

abbrev Report (K : Type) := State (Ports K) × Prop

theorem finite_report (K : Type) [Finite K] : Finite (Report K) := by
  let : Finite (State (Ports K)) := finite_state _
  let : Finite Prop := finite_prop
  infer_instance

def step (f : K → K) (r : K → K → Prop) (s : Report K) : Report K :=
  let u := machine.update (rename f) (add r) s.1
  (u,s.2 ∧ Capacity u)

noncomputable def combine (p q : K → K → Prop) (s t : Report K) : Report K :=
  let u := splice p q s.1 t.1
  (u,s.2 ∧ t.2 ∧ Guard p q s.1 t.1 ∧ Capacity u)

/-- The two initial states have zero and one vertex respectively. -/
noncomputable def run : {X : Type} → Script K X → Report K
  | _, .empty => (machine.view (blank K),True)
  | _, .leaf i => (machine.view (atom i),True)
  | _, .unary f r t => step f r (run t)
  | _, .fork p q l r => combine p q (run l) (run r)

theorem run_spec (t : Script K V) :
    (run t).1 = machine.view (graph t) ∧ ((run t).2 ↔ Legal t) := by
  induction t with
  | empty => exact ⟨rfl,Iff.rfl⟩
  | leaf i => exact ⟨rfl,Iff.rfl⟩
  | unary f r t ih =>
    have eq : machine.update (rename f) (add r) (run t).1 =
        machine.view ((graph t).rewrite (rename f) (add r)) := by
      rw [ih.1,machine.rewrite_ok]
    have cap : Capacity (machine.update (rename f) (add r) (run t).1) ↔
        Room ((graph t).rewrite (rename f) (add r)) := by
      rw [eq]
      exact capacity_iff _
    rw [run,graph,Legal]
    exact ⟨eq,and_congr ih.2 cap⟩
  | fork p q l r il ir =>
    have eq : splice p q (run l).1 (run r).1 =
        machine.view (Graph.splice p q (graph l) (graph r)) := by
      rw [il.1,ir.1,splice_ok]
    have recorded : Guard p q (run l).1 (run r).1 ↔ Recorded p q (graph l) (graph r) := by
      rw [il.1,ir.1]
      exact guard_iff p q _ _
    have cap : Capacity (splice p q (run l).1 (run r).1) ↔
        Room (Graph.splice p q (graph l) (graph r)) := by
      rw [eq]
      exact capacity_iff _
    rw [run,graph,Legal]
    exact ⟨eq,and_congr il.2 (and_congr ir.2 (and_congr recorded cap))⟩

def Pass (s : Report K) : Prop := s.2 ∧ Closed s.1 ∧ Accept s.1

theorem pass_iff [Fintype V] {lt : V → V → Prop} [DecidableRel lt]
    [IsStrictOrder V lt] (t : Script K V) {S : V → V → Bool}
    (sel : ∀ x y, (graph t).edge true x y ↔ S x y = true)
    (reach : ∀ x y, lt x y ↔ Relation.TransGen ((graph t).edge false) x y) :
    Pass (run t) ↔ Legal t ∧ (∀ out x, slot out ((graph t).color x) = false) ∧
      Feasible (coversB lt) S := by
  obtain ⟨eq,legal⟩ := run_spec t
  rw [Pass,eq,legal,closed_iff,accept_iff _ sel reach]

end Script
end HasseJump.Clique.Verifier
