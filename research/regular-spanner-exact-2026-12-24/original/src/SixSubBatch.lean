import SixBatch
open Finset
namespace ShapeReduction
def rightRegFor (W:Finset (Fin 6×Fin 6)) : Finset (Finset (Fin 6×Fin 6)) :=
  (right6.powersetCard 6).filter (fun V=>reg6Q (W∪V))
theorem sixBatch_of_filtered (W:Finset (Fin 6×Fin 6))
    (h:∀ V∈rightRegFor W,∀ A∈(W∪V).powersetCard 6,¬covers6 A (W∪V)) : sixBatch W := by
  intro V hV hr
  exact h V (mem_filter.mpr ⟨hV,hr⟩)
#print axioms sixBatch_of_filtered
end ShapeReduction
