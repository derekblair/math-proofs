import SixSubBatch
open Finset
namespace ShapeReduction
set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem sixC134_1 : ∀ A∈({(0,1),(0,3),(0,4)}∪{(1,2),(1,4),(2,3),(2,5),(3,5),(4,5)}:Finset (Fin 6×Fin 6)).powersetCard 6,¬covers6 A ({(0,1),(0,3),(0,4)}∪{(1,2),(1,4),(2,3),(2,5),(3,5),(4,5)}) := by
  have hroster : ({(0,1),(0,3),(0,4)}∪{(1,2),(1,4),(2,3),(2,5),(3,5),(4,5)}:Finset (Fin 6×Fin 6)).powersetCard 6={{(0,1),(0,3),(0,4),(1,2),(1,4),(2,3)},{(0,1),(0,3),(0,4),(1,2),(1,4),(2,5)},{(0,1),(0,3),(0,4),(1,2),(1,4),(3,5)},{(0,1),(0,3),(0,4),(1,2),(1,4),(4,5)},{(0,1),(0,3),(0,4),(1,2),(2,3),(2,5)},{(0,1),(0,3),(0,4),(1,2),(2,3),(3,5)},{(0,1),(0,3),(0,4),(1,2),(2,3),(4,5)},{(0,1),(0,3),(0,4),(1,2),(2,5),(3,5)},{(0,1),(0,3),(0,4),(1,2),(2,5),(4,5)},{(0,1),(0,3),(0,4),(1,2),(3,5),(4,5)},{(0,1),(0,3),(0,4),(1,4),(2,3),(2,5)},{(0,1),(0,3),(0,4),(1,4),(2,3),(3,5)},{(0,1),(0,3),(0,4),(1,4),(2,3),(4,5)},{(0,1),(0,3),(0,4),(1,4),(2,5),(3,5)},{(0,1),(0,3),(0,4),(1,4),(2,5),(4,5)},{(0,1),(0,3),(0,4),(1,4),(3,5),(4,5)},{(0,1),(0,3),(0,4),(2,3),(2,5),(3,5)},{(0,1),(0,3),(0,4),(2,3),(2,5),(4,5)},{(0,1),(0,3),(0,4),(2,3),(3,5),(4,5)},{(0,1),(0,3),(0,4),(2,5),(3,5),(4,5)},{(0,1),(0,3),(1,2),(1,4),(2,3),(2,5)},{(0,1),(0,3),(1,2),(1,4),(2,3),(3,5)},{(0,1),(0,3),(1,2),(1,4),(2,3),(4,5)},{(0,1),(0,3),(1,2),(1,4),(2,5),(3,5)},{(0,1),(0,3),(1,2),(1,4),(2,5),(4,5)},{(0,1),(0,3),(1,2),(1,4),(3,5),(4,5)},{(0,1),(0,3),(1,2),(2,3),(2,5),(3,5)},{(0,1),(0,3),(1,2),(2,3),(2,5),(4,5)},{(0,1),(0,3),(1,2),(2,3),(3,5),(4,5)},{(0,1),(0,3),(1,2),(2,5),(3,5),(4,5)},{(0,1),(0,3),(1,4),(2,3),(2,5),(3,5)},{(0,1),(0,3),(1,4),(2,3),(2,5),(4,5)},{(0,1),(0,3),(1,4),(2,3),(3,5),(4,5)},{(0,1),(0,3),(1,4),(2,5),(3,5),(4,5)},{(0,1),(0,3),(2,3),(2,5),(3,5),(4,5)},{(0,1),(0,4),(1,2),(1,4),(2,3),(2,5)},{(0,1),(0,4),(1,2),(1,4),(2,3),(3,5)},{(0,1),(0,4),(1,2),(1,4),(2,3),(4,5)},{(0,1),(0,4),(1,2),(1,4),(2,5),(3,5)},{(0,1),(0,4),(1,2),(1,4),(2,5),(4,5)},{(0,1),(0,4),(1,2),(1,4),(3,5),(4,5)},{(0,1),(0,4),(1,2),(2,3),(2,5),(3,5)},{(0,1),(0,4),(1,2),(2,3),(2,5),(4,5)},{(0,1),(0,4),(1,2),(2,3),(3,5),(4,5)},{(0,1),(0,4),(1,2),(2,5),(3,5),(4,5)},{(0,1),(0,4),(1,4),(2,3),(2,5),(3,5)},{(0,1),(0,4),(1,4),(2,3),(2,5),(4,5)},{(0,1),(0,4),(1,4),(2,3),(3,5),(4,5)},{(0,1),(0,4),(1,4),(2,5),(3,5),(4,5)},{(0,1),(0,4),(2,3),(2,5),(3,5),(4,5)},{(0,1),(1,2),(1,4),(2,3),(2,5),(3,5)},{(0,1),(1,2),(1,4),(2,3),(2,5),(4,5)},{(0,1),(1,2),(1,4),(2,3),(3,5),(4,5)},{(0,1),(1,2),(1,4),(2,5),(3,5),(4,5)},{(0,1),(1,2),(2,3),(2,5),(3,5),(4,5)},{(0,1),(1,4),(2,3),(2,5),(3,5),(4,5)},{(0,3),(0,4),(1,2),(1,4),(2,3),(2,5)},{(0,3),(0,4),(1,2),(1,4),(2,3),(3,5)},{(0,3),(0,4),(1,2),(1,4),(2,3),(4,5)},{(0,3),(0,4),(1,2),(1,4),(2,5),(3,5)},{(0,3),(0,4),(1,2),(1,4),(2,5),(4,5)},{(0,3),(0,4),(1,2),(1,4),(3,5),(4,5)},{(0,3),(0,4),(1,2),(2,3),(2,5),(3,5)},{(0,3),(0,4),(1,2),(2,3),(2,5),(4,5)},{(0,3),(0,4),(1,2),(2,3),(3,5),(4,5)},{(0,3),(0,4),(1,2),(2,5),(3,5),(4,5)},{(0,3),(0,4),(1,4),(2,3),(2,5),(3,5)},{(0,3),(0,4),(1,4),(2,3),(2,5),(4,5)},{(0,3),(0,4),(1,4),(2,3),(3,5),(4,5)},{(0,3),(0,4),(1,4),(2,5),(3,5),(4,5)},{(0,3),(0,4),(2,3),(2,5),(3,5),(4,5)},{(0,3),(1,2),(1,4),(2,3),(2,5),(3,5)},{(0,3),(1,2),(1,4),(2,3),(2,5),(4,5)},{(0,3),(1,2),(1,4),(2,3),(3,5),(4,5)},{(0,3),(1,2),(1,4),(2,5),(3,5),(4,5)},{(0,3),(1,2),(2,3),(2,5),(3,5),(4,5)},{(0,3),(1,4),(2,3),(2,5),(3,5),(4,5)},{(0,4),(1,2),(1,4),(2,3),(2,5),(3,5)},{(0,4),(1,2),(1,4),(2,3),(2,5),(4,5)},{(0,4),(1,2),(1,4),(2,3),(3,5),(4,5)},{(0,4),(1,2),(1,4),(2,5),(3,5),(4,5)},{(0,4),(1,2),(2,3),(2,5),(3,5),(4,5)},{(0,4),(1,4),(2,3),(2,5),(3,5),(4,5)},{(1,2),(1,4),(2,3),(2,5),(3,5),(4,5)}} := by decide +kernel
  intro A hA
  rw [hroster] at hA
  simp only [mem_insert,mem_singleton] at hA
  rcases hA with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(0,4),(1,2),(1,4),(2,3)} 2 5) (h 2 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(0,4),(1,2),(1,4),(2,5)} 2 3) (h 2 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(0,4),(1,2),(1,4),(3,5)} 2 3) (h 2 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(0,4),(1,2),(1,4),(4,5)} 2 3) (h 2 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(0,4),(1,2),(2,3),(2,5)} 4 5) (h 4 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(0,4),(1,2),(2,3),(3,5)} 4 5) (h 4 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(0,4),(1,2),(2,3),(4,5)} 2 5) (h 2 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(0,4),(1,2),(2,5),(3,5)} 4 5) (h 4 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(0,4),(1,2),(2,5),(4,5)} 2 3) (h 2 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(0,4),(1,2),(3,5),(4,5)} 2 3) (h 2 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(0,4),(1,4),(2,3),(2,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(0,4),(1,4),(2,3),(3,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(0,4),(1,4),(2,3),(4,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(0,4),(1,4),(2,5),(3,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(0,4),(1,4),(2,5),(4,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(0,4),(1,4),(3,5),(4,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(0,4),(2,3),(2,5),(3,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(0,4),(2,3),(2,5),(4,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(0,4),(2,3),(3,5),(4,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(0,4),(2,5),(3,5),(4,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(1,2),(1,4),(2,3),(2,5)} 4 5) (h 4 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(1,2),(1,4),(2,3),(3,5)} 4 5) (h 4 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(1,2),(1,4),(2,3),(4,5)} 2 5) (h 2 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(1,2),(1,4),(2,5),(3,5)} 4 5) (h 4 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(1,2),(1,4),(2,5),(4,5)} 2 3) (h 2 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(1,2),(1,4),(3,5),(4,5)} 2 3) (h 2 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(1,2),(2,3),(2,5),(3,5)} 0 4) (h 0 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(1,2),(2,3),(2,5),(4,5)} 0 4) (h 0 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(1,2),(2,3),(3,5),(4,5)} 0 4) (h 0 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(1,2),(2,5),(3,5),(4,5)} 0 4) (h 0 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(1,4),(2,3),(2,5),(3,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(1,4),(2,3),(2,5),(4,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(1,4),(2,3),(3,5),(4,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(1,4),(2,5),(3,5),(4,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,3),(2,3),(2,5),(3,5),(4,5)} 0 4) (h 0 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,4),(1,2),(1,4),(2,3),(2,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,4),(1,2),(1,4),(2,3),(3,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,4),(1,2),(1,4),(2,3),(4,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,4),(1,2),(1,4),(2,5),(3,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,4),(1,2),(1,4),(2,5),(4,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,4),(1,2),(1,4),(3,5),(4,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,4),(1,2),(2,3),(2,5),(3,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,4),(1,2),(2,3),(2,5),(4,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,4),(1,2),(2,3),(3,5),(4,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,4),(1,2),(2,5),(3,5),(4,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,4),(1,4),(2,3),(2,5),(3,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,4),(1,4),(2,3),(2,5),(4,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,4),(1,4),(2,3),(3,5),(4,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,4),(1,4),(2,5),(3,5),(4,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,4),(2,3),(2,5),(3,5),(4,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(1,2),(1,4),(2,3),(2,5),(3,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(1,2),(1,4),(2,3),(2,5),(4,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(1,2),(1,4),(2,3),(3,5),(4,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(1,2),(1,4),(2,5),(3,5),(4,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(1,2),(2,3),(2,5),(3,5),(4,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(1,4),(2,3),(2,5),(3,5),(4,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,3),(0,4),(1,2),(1,4),(2,3),(2,5)} 4 5) (h 4 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,3),(0,4),(1,2),(1,4),(2,3),(3,5)} 4 5) (h 4 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,3),(0,4),(1,2),(1,4),(2,3),(4,5)} 2 5) (h 2 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,3),(0,4),(1,2),(1,4),(2,5),(3,5)} 4 5) (h 4 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,3),(0,4),(1,2),(1,4),(2,5),(4,5)} 2 3) (h 2 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,3),(0,4),(1,2),(1,4),(3,5),(4,5)} 2 3) (h 2 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,3),(0,4),(1,2),(2,3),(2,5),(3,5)} 0 1) (h 0 1 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,3),(0,4),(1,2),(2,3),(2,5),(4,5)} 0 1) (h 0 1 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,3),(0,4),(1,2),(2,3),(3,5),(4,5)} 0 1) (h 0 1 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,3),(0,4),(1,2),(2,5),(3,5),(4,5)} 0 1) (h 0 1 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,3),(0,4),(1,4),(2,3),(2,5),(3,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,3),(0,4),(1,4),(2,3),(2,5),(4,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,3),(0,4),(1,4),(2,3),(3,5),(4,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,3),(0,4),(1,4),(2,5),(3,5),(4,5)} 1 2) (h 1 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,3),(0,4),(2,3),(2,5),(3,5),(4,5)} 0 1) (h 0 1 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,3),(1,2),(1,4),(2,3),(2,5),(3,5)} 0 1) (h 0 1 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,3),(1,2),(1,4),(2,3),(2,5),(4,5)} 0 1) (h 0 1 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,3),(1,2),(1,4),(2,3),(3,5),(4,5)} 0 1) (h 0 1 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,3),(1,2),(1,4),(2,5),(3,5),(4,5)} 0 1) (h 0 1 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,3),(1,2),(2,3),(2,5),(3,5),(4,5)} 0 1) (h 0 1 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,3),(1,4),(2,3),(2,5),(3,5),(4,5)} 0 1) (h 0 1 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(1,2),(1,4),(2,3),(2,5),(3,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(1,2),(1,4),(2,3),(2,5),(4,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(1,2),(1,4),(2,3),(3,5),(4,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(1,2),(1,4),(2,5),(3,5),(4,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(1,2),(2,3),(2,5),(3,5),(4,5)} 0 1) (h 0 1 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,4),(1,4),(2,3),(2,5),(3,5),(4,5)} 0 3) (h 0 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(1,2),(1,4),(2,3),(2,5),(3,5),(4,5)} 0 1) (h 0 1 (by decide))
#print axioms sixC134_1
end ShapeReduction
