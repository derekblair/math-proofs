import Haar319FullRows
import Haar319ConcreteWitnessTrace

namespace Haar319Matrix

/-- A simple cycle in the concrete port graph, specified by its edge labels.
Every successive vertex is a groupStep edge by construction, and the list
of preceding vertices omits only the repeated final vertex. -/
def HasConcreteCycle (n : Nat) : Prop :=
  3 ≤ n ∧ ∃ w : List (Fin 3), w.length = n ∧
    w.foldl groupStep (true,1) = (true,1) ∧
    (beforeMoves groupStep (true,1) w).Nodup

theorem concreteCycle46 : HasConcreteCycle 46 :=
  ⟨by decide, Haar319.w46, Haar319.lengths.1, concreteClose46, concreteVertices46⟩

theorem concreteCycle64 : HasConcreteCycle 64 :=
  ⟨by decide, Haar319.w64, Haar319.lengths.2, concreteClose64, concreteVertices64⟩

#print axioms concreteCycle46
#print axioms concreteCycle64
end Haar319Matrix
