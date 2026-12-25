import SixSubBatch
open Finset
namespace ShapeReduction
set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem sixC245_2 : ∀ A∈({(0,2),(0,4),(0,5)}∪{(1,2),(1,3),(1,5),(2,3),(3,4),(4,5)}:Finset (Fin 6×Fin 6)).powersetCard 6,¬covers6 A ({(0,2),(0,4),(0,5)}∪{(1,2),(1,3),(1,5),(2,3),(3,4),(4,5)}) := by
  have hroster : ({(0,2),(0,4),(0,5)}∪{(1,2),(1,3),(1,5),(2,3),(3,4),(4,5)}:Finset (Fin 6×Fin 6)).powersetCard 6={{(0,2),(0,4),(0,5),(1,2),(1,3),(1,5)},{(0,2),(0,4),(0,5),(1,2),(1,3),(2,3)},{(0,2),(0,4),(0,5),(1,2),(1,3),(3,4)},{(0,2),(0,4),(0,5),(1,2),(1,3),(4,5)},{(0,2),(0,4),(0,5),(1,2),(1,5),(2,3)},{(0,2),(0,4),(0,5),(1,2),(1,5),(3,4)},{(0,2),(0,4),(0,5),(1,2),(1,5),(4,5)},{(0,2),(0,4),(0,5),(1,2),(2,3),(3,4)},{(0,2),(0,4),(0,5),(1,2),(2,3),(4,5)},{(0,2),(0,4),(0,5),(1,2),(3,4),(4,5)},{(0,2),(0,4),(0,5),(1,3),(1,5),(2,3)},{(0,2),(0,4),(0,5),(1,3),(1,5),(3,4)},{(0,2),(0,4),(0,5),(1,3),(1,5),(4,5)},{(0,2),(0,4),(0,5),(1,3),(2,3),(3,4)},{(0,2),(0,4),(0,5),(1,3),(2,3),(4,5)},{(0,2),(0,4),(0,5),(1,3),(3,4),(4,5)},{(0,2),(0,4),(0,5),(1,5),(2,3),(3,4)},{(0,2),(0,4),(0,5),(1,5),(2,3),(4,5)},{(0,2),(0,4),(0,5),(1,5),(3,4),(4,5)},{(0,2),(0,4),(0,5),(2,3),(3,4),(4,5)},{(0,2),(0,4),(1,2),(1,3),(1,5),(2,3)},{(0,2),(0,4),(1,2),(1,3),(1,5),(3,4)},{(0,2),(0,4),(1,2),(1,3),(1,5),(4,5)},{(0,2),(0,4),(1,2),(1,3),(2,3),(3,4)},{(0,2),(0,4),(1,2),(1,3),(2,3),(4,5)},{(0,2),(0,4),(1,2),(1,3),(3,4),(4,5)},{(0,2),(0,4),(1,2),(1,5),(2,3),(3,4)},{(0,2),(0,4),(1,2),(1,5),(2,3),(4,5)},{(0,2),(0,4),(1,2),(1,5),(3,4),(4,5)},{(0,2),(0,4),(1,2),(2,3),(3,4),(4,5)},{(0,2),(0,4),(1,3),(1,5),(2,3),(3,4)},{(0,2),(0,4),(1,3),(1,5),(2,3),(4,5)},{(0,2),(0,4),(1,3),(1,5),(3,4),(4,5)},{(0,2),(0,4),(1,3),(2,3),(3,4),(4,5)},{(0,2),(0,4),(1,5),(2,3),(3,4),(4,5)},{(0,2),(0,5),(1,2),(1,3),(1,5),(2,3)},{(0,2),(0,5),(1,2),(1,3),(1,5),(3,4)},{(0,2),(0,5),(1,2),(1,3),(1,5),(4,5)},{(0,2),(0,5),(1,2),(1,3),(2,3),(3,4)},{(0,2),(0,5),(1,2),(1,3),(2,3),(4,5)},{(0,2),(0,5),(1,2),(1,3),(3,4),(4,5)},{(0,2),(0,5),(1,2),(1,5),(2,3),(3,4)},{(0,2),(0,5),(1,2),(1,5),(2,3),(4,5)},{(0,2),(0,5),(1,2),(1,5),(3,4),(4,5)},{(0,2),(0,5),(1,2),(2,3),(3,4),(4,5)},{(0,2),(0,5),(1,3),(1,5),(2,3),(3,4)},{(0,2),(0,5),(1,3),(1,5),(2,3),(4,5)},{(0,2),(0,5),(1,3),(1,5),(3,4),(4,5)},{(0,2),(0,5),(1,3),(2,3),(3,4),(4,5)},{(0,2),(0,5),(1,5),(2,3),(3,4),(4,5)},{(0,2),(1,2),(1,3),(1,5),(2,3),(3,4)},{(0,2),(1,2),(1,3),(1,5),(2,3),(4,5)},{(0,2),(1,2),(1,3),(1,5),(3,4),(4,5)},{(0,2),(1,2),(1,3),(2,3),(3,4),(4,5)},{(0,2),(1,2),(1,5),(2,3),(3,4),(4,5)},{(0,2),(1,3),(1,5),(2,3),(3,4),(4,5)},{(0,4),(0,5),(1,2),(1,3),(1,5),(2,3)},{(0,4),(0,5),(1,2),(1,3),(1,5),(3,4)},{(0,4),(0,5),(1,2),(1,3),(1,5),(4,5)},{(0,4),(0,5),(1,2),(1,3),(2,3),(3,4)},{(0,4),(0,5),(1,2),(1,3),(2,3),(4,5)},{(0,4),(0,5),(1,2),(1,3),(3,4),(4,5)},{(0,4),(0,5),(1,2),(1,5),(2,3),(3,4)},{(0,4),(0,5),(1,2),(1,5),(2,3),(4,5)},{(0,4),(0,5),(1,2),(1,5),(3,4),(4,5)},{(0,4),(0,5),(1,2),(2,3),(3,4),(4,5)},{(0,4),(0,5),(1,3),(1,5),(2,3),(3,4)},{(0,4),(0,5),(1,3),(1,5),(2,3),(4,5)},{(0,4),(0,5),(1,3),(1,5),(3,4),(4,5)},{(0,4),(0,5),(1,3),(2,3),(3,4),(4,5)},{(0,4),(0,5),(1,5),(2,3),(3,4),(4,5)},{(0,4),(1,2),(1,3),(1,5),(2,3),(3,4)},{(0,4),(1,2),(1,3),(1,5),(2,3),(4,5)},{(0,4),(1,2),(1,3),(1,5),(3,4),(4,5)},{(0,4),(1,2),(1,3),(2,3),(3,4),(4,5)},{(0,4),(1,2),(1,5),(2,3),(3,4),(4,5)},{(0,4),(1,3),(1,5),(2,3),(3,4),(4,5)},{(0,5),(1,2),(1,3),(1,5),(2,3),(3,4)},{(0,5),(1,2),(1,3),(1,5),(2,3),(4,5)},{(0,5),(1,2),(1,3),(1,5),(3,4),(4,5)},{(0,5),(1,2),(1,3),(2,3),(3,4),(4,5)},{(0,5),(1,2),(1,5),(2,3),(3,4),(4,5)},{(0,5),(1,3),(1,5),(2,3),(3,4),(4,5)},{(1,2),(1,3),(1,5),(2,3),(3,4),(4,5)}} := by decide +kernel
  intro A hA
  rw [hroster] at hA
  simp only [mem_insert,mem_singleton] at hA
  rcases hA with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(0,5),(1,2),(1,3),(1,5)} 3 4) (h 3 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(0,5),(1,2),(1,3),(2,3)} 1 5) (h 1 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(0,5),(1,2),(1,3),(3,4)} 1 5) (h 1 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(0,5),(1,2),(1,3),(4,5)} 1 5) (h 1 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(0,5),(1,2),(1,5),(2,3)} 3 4) (h 3 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(0,5),(1,2),(1,5),(3,4)} 1 3) (h 1 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(0,5),(1,2),(1,5),(4,5)} 1 3) (h 1 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(0,5),(1,2),(2,3),(3,4)} 1 5) (h 1 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(0,5),(1,2),(2,3),(4,5)} 1 5) (h 1 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(0,5),(1,2),(3,4),(4,5)} 1 3) (h 1 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(0,5),(1,3),(1,5),(2,3)} 3 4) (h 3 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(0,5),(1,3),(1,5),(3,4)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(0,5),(1,3),(1,5),(4,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(0,5),(1,3),(2,3),(3,4)} 1 5) (h 1 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(0,5),(1,3),(2,3),(4,5)} 1 5) (h 1 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(0,5),(1,3),(3,4),(4,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(0,5),(1,5),(2,3),(3,4)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(0,5),(1,5),(2,3),(4,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(0,5),(1,5),(3,4),(4,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(0,5),(2,3),(3,4),(4,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(1,2),(1,3),(1,5),(2,3)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(1,2),(1,3),(1,5),(3,4)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(1,2),(1,3),(1,5),(4,5)} 3 4) (h 3 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(1,2),(1,3),(2,3),(3,4)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(1,2),(1,3),(2,3),(4,5)} 1 5) (h 1 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(1,2),(1,3),(3,4),(4,5)} 1 5) (h 1 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(1,2),(1,5),(2,3),(3,4)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(1,2),(1,5),(2,3),(4,5)} 3 4) (h 3 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(1,2),(1,5),(3,4),(4,5)} 1 3) (h 1 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(1,2),(2,3),(3,4),(4,5)} 1 5) (h 1 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(1,3),(1,5),(2,3),(3,4)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(1,3),(1,5),(2,3),(4,5)} 3 4) (h 3 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(1,3),(1,5),(3,4),(4,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(1,3),(2,3),(3,4),(4,5)} 1 5) (h 1 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,4),(1,5),(2,3),(3,4),(4,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,2),(1,3),(1,5),(2,3)} 0 4) (h 0 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,2),(1,3),(1,5),(3,4)} 0 4) (h 0 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,2),(1,3),(1,5),(4,5)} 3 4) (h 3 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,2),(1,3),(2,3),(3,4)} 0 4) (h 0 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,2),(1,3),(2,3),(4,5)} 1 5) (h 1 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,2),(1,3),(3,4),(4,5)} 1 5) (h 1 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,2),(1,5),(2,3),(3,4)} 0 4) (h 0 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,2),(1,5),(2,3),(4,5)} 3 4) (h 3 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,2),(1,5),(3,4),(4,5)} 1 3) (h 1 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,2),(2,3),(3,4),(4,5)} 1 5) (h 1 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,3),(1,5),(2,3),(3,4)} 0 4) (h 0 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,3),(1,5),(2,3),(4,5)} 3 4) (h 3 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,3),(1,5),(3,4),(4,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,3),(2,3),(3,4),(4,5)} 1 5) (h 1 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,5),(2,3),(3,4),(4,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(1,2),(1,3),(1,5),(2,3),(3,4)} 0 4) (h 0 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(1,2),(1,3),(1,5),(2,3),(4,5)} 0 4) (h 0 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(1,2),(1,3),(1,5),(3,4),(4,5)} 0 4) (h 0 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(1,2),(1,3),(2,3),(3,4),(4,5)} 0 4) (h 0 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(1,2),(1,5),(2,3),(3,4),(4,5)} 0 4) (h 0 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(1,3),(1,5),(2,3),(3,4),(4,5)} 0 4) (h 0 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(0,5),(1,2),(1,3),(1,5),(2,3)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(0,5),(1,2),(1,3),(1,5),(3,4)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(0,5),(1,2),(1,3),(1,5),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(0,5),(1,2),(1,3),(2,3),(3,4)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(0,5),(1,2),(1,3),(2,3),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(0,5),(1,2),(1,3),(3,4),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(0,5),(1,2),(1,5),(2,3),(3,4)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(0,5),(1,2),(1,5),(2,3),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(0,5),(1,2),(1,5),(3,4),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(0,5),(1,2),(2,3),(3,4),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(0,5),(1,3),(1,5),(2,3),(3,4)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(0,5),(1,3),(1,5),(2,3),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(0,5),(1,3),(1,5),(3,4),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(0,5),(1,3),(2,3),(3,4),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(0,5),(1,5),(2,3),(3,4),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(1,2),(1,3),(1,5),(2,3),(3,4)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(1,2),(1,3),(1,5),(2,3),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(1,2),(1,3),(1,5),(3,4),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(1,2),(1,3),(2,3),(3,4),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(1,2),(1,5),(2,3),(3,4),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(1,3),(1,5),(2,3),(3,4),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,5),(1,2),(1,3),(1,5),(2,3),(3,4)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,5),(1,2),(1,3),(1,5),(2,3),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,5),(1,2),(1,3),(1,5),(3,4),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,5),(1,2),(1,3),(2,3),(3,4),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,5),(1,2),(1,5),(2,3),(3,4),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,5),(1,3),(1,5),(2,3),(3,4),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(1,2),(1,3),(1,5),(2,3),(3,4),(4,5)} 0 2) (h 0 2 (by decide))
#print axioms sixC245_2
end ShapeReduction
