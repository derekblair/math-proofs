import LiteralWordRuns
import ActualRunSccBudget

namespace LiteralRunCrossings
open LiteralWordRuns ActualRunSccBudget

variable {Q Alphabet : Type*} [Fintype Q]

def anyLabel (A : Alphabet → Matrix Q Q ℕ) (s t : Q) : Prop :=
  ∃ a, 0 < A a s t

theorem crossed_windows {W : Type*} (A : Alphabet → Matrix Q Q ℕ)
    (w : List Alphabet) (s t : Q) (r : ValidStates A w s t)
    (S : Finset W) (a b : W → Fin (w.length+1))
    (hwindow : ∀ i ∈ S, a i ≤ b i ∧
      ¬ Relation.ReflTransGen (anyLabel A) (r.val (b i)) (r.val (a i)))
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → b i ≤ a j ∨ b j ≤ a i) :
    S.card + 1 ≤ Fintype.card Q :=
  finite_run_crossed_windows (anyLabel A) w.length r.val
    (fun i => ⟨w.get i,r.property.2.2 i⟩) S a b hwindow hdisj

theorem boundary_steps (A : Alphabet → Matrix Q Q ℕ)
    (w : List Alphabet) (s t : Q) (r : ValidStates A w s t) :
    (boundarySteps (anyLabel A) r.val).card+1 ≤ Fintype.card Q :=
  finite_run_boundary_steps (anyLabel A) w.length r.val
    (fun i => ⟨w.get i,r.property.2.2 i⟩)

#print axioms crossed_windows
#print axioms boundary_steps
end LiteralRunCrossings
