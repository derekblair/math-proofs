import SixSubBatch
open Finset
namespace ShapeReduction
set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem sixC125_0 : ∀ A∈({(0,1),(0,2),(0,5)}∪{(1,2),(1,3),(2,4),(3,4),(3,5),(4,5)}:Finset (Fin 6×Fin 6)).powersetCard 6,¬covers6 A ({(0,1),(0,2),(0,5)}∪{(1,2),(1,3),(2,4),(3,4),(3,5),(4,5)}) := by
  have hroster : ({(0,1),(0,2),(0,5)}∪{(1,2),(1,3),(2,4),(3,4),(3,5),(4,5)}:Finset (Fin 6×Fin 6)).powersetCard 6={{(0,1),(0,2),(0,5),(1,2),(1,3),(2,4)},{(0,1),(0,2),(0,5),(1,2),(1,3),(3,4)},{(0,1),(0,2),(0,5),(1,2),(1,3),(3,5)},{(0,1),(0,2),(0,5),(1,2),(1,3),(4,5)},{(0,1),(0,2),(0,5),(1,2),(2,4),(3,4)},{(0,1),(0,2),(0,5),(1,2),(2,4),(3,5)},{(0,1),(0,2),(0,5),(1,2),(2,4),(4,5)},{(0,1),(0,2),(0,5),(1,2),(3,4),(3,5)},{(0,1),(0,2),(0,5),(1,2),(3,4),(4,5)},{(0,1),(0,2),(0,5),(1,2),(3,5),(4,5)},{(0,1),(0,2),(0,5),(1,3),(2,4),(3,4)},{(0,1),(0,2),(0,5),(1,3),(2,4),(3,5)},{(0,1),(0,2),(0,5),(1,3),(2,4),(4,5)},{(0,1),(0,2),(0,5),(1,3),(3,4),(3,5)},{(0,1),(0,2),(0,5),(1,3),(3,4),(4,5)},{(0,1),(0,2),(0,5),(1,3),(3,5),(4,5)},{(0,1),(0,2),(0,5),(2,4),(3,4),(3,5)},{(0,1),(0,2),(0,5),(2,4),(3,4),(4,5)},{(0,1),(0,2),(0,5),(2,4),(3,5),(4,5)},{(0,1),(0,2),(0,5),(3,4),(3,5),(4,5)},{(0,1),(0,2),(1,2),(1,3),(2,4),(3,4)},{(0,1),(0,2),(1,2),(1,3),(2,4),(3,5)},{(0,1),(0,2),(1,2),(1,3),(2,4),(4,5)},{(0,1),(0,2),(1,2),(1,3),(3,4),(3,5)},{(0,1),(0,2),(1,2),(1,3),(3,4),(4,5)},{(0,1),(0,2),(1,2),(1,3),(3,5),(4,5)},{(0,1),(0,2),(1,2),(2,4),(3,4),(3,5)},{(0,1),(0,2),(1,2),(2,4),(3,4),(4,5)},{(0,1),(0,2),(1,2),(2,4),(3,5),(4,5)},{(0,1),(0,2),(1,2),(3,4),(3,5),(4,5)},{(0,1),(0,2),(1,3),(2,4),(3,4),(3,5)},{(0,1),(0,2),(1,3),(2,4),(3,4),(4,5)},{(0,1),(0,2),(1,3),(2,4),(3,5),(4,5)},{(0,1),(0,2),(1,3),(3,4),(3,5),(4,5)},{(0,1),(0,2),(2,4),(3,4),(3,5),(4,5)},{(0,1),(0,5),(1,2),(1,3),(2,4),(3,4)},{(0,1),(0,5),(1,2),(1,3),(2,4),(3,5)},{(0,1),(0,5),(1,2),(1,3),(2,4),(4,5)},{(0,1),(0,5),(1,2),(1,3),(3,4),(3,5)},{(0,1),(0,5),(1,2),(1,3),(3,4),(4,5)},{(0,1),(0,5),(1,2),(1,3),(3,5),(4,5)},{(0,1),(0,5),(1,2),(2,4),(3,4),(3,5)},{(0,1),(0,5),(1,2),(2,4),(3,4),(4,5)},{(0,1),(0,5),(1,2),(2,4),(3,5),(4,5)},{(0,1),(0,5),(1,2),(3,4),(3,5),(4,5)},{(0,1),(0,5),(1,3),(2,4),(3,4),(3,5)},{(0,1),(0,5),(1,3),(2,4),(3,4),(4,5)},{(0,1),(0,5),(1,3),(2,4),(3,5),(4,5)},{(0,1),(0,5),(1,3),(3,4),(3,5),(4,5)},{(0,1),(0,5),(2,4),(3,4),(3,5),(4,5)},{(0,1),(1,2),(1,3),(2,4),(3,4),(3,5)},{(0,1),(1,2),(1,3),(2,4),(3,4),(4,5)},{(0,1),(1,2),(1,3),(2,4),(3,5),(4,5)},{(0,1),(1,2),(1,3),(3,4),(3,5),(4,5)},{(0,1),(1,2),(2,4),(3,4),(3,5),(4,5)},{(0,1),(1,3),(2,4),(3,4),(3,5),(4,5)},{(0,2),(0,5),(1,2),(1,3),(2,4),(3,4)},{(0,2),(0,5),(1,2),(1,3),(2,4),(3,5)},{(0,2),(0,5),(1,2),(1,3),(2,4),(4,5)},{(0,2),(0,5),(1,2),(1,3),(3,4),(3,5)},{(0,2),(0,5),(1,2),(1,3),(3,4),(4,5)},{(0,2),(0,5),(1,2),(1,3),(3,5),(4,5)},{(0,2),(0,5),(1,2),(2,4),(3,4),(3,5)},{(0,2),(0,5),(1,2),(2,4),(3,4),(4,5)},{(0,2),(0,5),(1,2),(2,4),(3,5),(4,5)},{(0,2),(0,5),(1,2),(3,4),(3,5),(4,5)},{(0,2),(0,5),(1,3),(2,4),(3,4),(3,5)},{(0,2),(0,5),(1,3),(2,4),(3,4),(4,5)},{(0,2),(0,5),(1,3),(2,4),(3,5),(4,5)},{(0,2),(0,5),(1,3),(3,4),(3,5),(4,5)},{(0,2),(0,5),(2,4),(3,4),(3,5),(4,5)},{(0,2),(1,2),(1,3),(2,4),(3,4),(3,5)},{(0,2),(1,2),(1,3),(2,4),(3,4),(4,5)},{(0,2),(1,2),(1,3),(2,4),(3,5),(4,5)},{(0,2),(1,2),(1,3),(3,4),(3,5),(4,5)},{(0,2),(1,2),(2,4),(3,4),(3,5),(4,5)},{(0,2),(1,3),(2,4),(3,4),(3,5),(4,5)},{(0,5),(1,2),(1,3),(2,4),(3,4),(3,5)},{(0,5),(1,2),(1,3),(2,4),(3,4),(4,5)},{(0,5),(1,2),(1,3),(2,4),(3,5),(4,5)},{(0,5),(1,2),(1,3),(3,4),(3,5),(4,5)},{(0,5),(1,2),(2,4),(3,4),(3,5),(4,5)},{(0,5),(1,3),(2,4),(3,4),(3,5),(4,5)},{(1,2),(1,3),(2,4),(3,4),(3,5),(4,5)}} := by decide +kernel
  intro A hA
  rw [hroster] at hA
  simp only [mem_insert,mem_singleton] at hA
  rcases hA with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(0,5),(1,2),(1,3),(2,4)} 3 4) (h 3 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(0,5),(1,2),(1,3),(3,4)} 2 4) (h 2 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(0,5),(1,2),(1,3),(3,5)} 2 4) (h 2 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(0,5),(1,2),(1,3),(4,5)} 2 4) (h 2 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(0,5),(1,2),(2,4),(3,4)} 1 3) (h 1 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(0,5),(1,2),(2,4),(3,5)} 1 3) (h 1 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(0,5),(1,2),(2,4),(4,5)} 1 3) (h 1 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(0,5),(1,2),(3,4),(3,5)} 1 3) (h 1 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(0,5),(1,2),(3,4),(4,5)} 1 3) (h 1 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(0,5),(1,2),(3,5),(4,5)} 1 3) (h 1 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(0,5),(1,3),(2,4),(3,4)} 3 5) (h 3 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(0,5),(1,3),(2,4),(3,5)} 3 4) (h 3 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(0,5),(1,3),(2,4),(4,5)} 3 4) (h 3 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(0,5),(1,3),(3,4),(3,5)} 2 4) (h 2 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(0,5),(1,3),(3,4),(4,5)} 2 4) (h 2 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(0,5),(1,3),(3,5),(4,5)} 2 4) (h 2 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(0,5),(2,4),(3,4),(3,5)} 1 3) (h 1 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(0,5),(2,4),(3,4),(4,5)} 1 3) (h 1 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(0,5),(2,4),(3,5),(4,5)} 1 3) (h 1 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(0,5),(3,4),(3,5),(4,5)} 1 3) (h 1 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(1,2),(1,3),(2,4),(3,4)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(1,2),(1,3),(2,4),(3,5)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(1,2),(1,3),(2,4),(4,5)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(1,2),(1,3),(3,4),(3,5)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(1,2),(1,3),(3,4),(4,5)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(1,2),(1,3),(3,5),(4,5)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(1,2),(2,4),(3,4),(3,5)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(1,2),(2,4),(3,4),(4,5)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(1,2),(2,4),(3,5),(4,5)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(1,2),(3,4),(3,5),(4,5)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(1,3),(2,4),(3,4),(3,5)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(1,3),(2,4),(3,4),(4,5)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(1,3),(2,4),(3,5),(4,5)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(1,3),(3,4),(3,5),(4,5)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,2),(2,4),(3,4),(3,5),(4,5)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,5),(1,2),(1,3),(2,4),(3,4)} 3 5) (h 3 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,5),(1,2),(1,3),(2,4),(3,5)} 3 4) (h 3 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,5),(1,2),(1,3),(2,4),(4,5)} 3 4) (h 3 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,5),(1,2),(1,3),(3,4),(3,5)} 2 4) (h 2 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,5),(1,2),(1,3),(3,4),(4,5)} 2 4) (h 2 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,5),(1,2),(1,3),(3,5),(4,5)} 2 4) (h 2 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,5),(1,2),(2,4),(3,4),(3,5)} 1 3) (h 1 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,5),(1,2),(2,4),(3,4),(4,5)} 1 3) (h 1 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,5),(1,2),(2,4),(3,5),(4,5)} 1 3) (h 1 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,5),(1,2),(3,4),(3,5),(4,5)} 1 3) (h 1 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,5),(1,3),(2,4),(3,4),(3,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,5),(1,3),(2,4),(3,4),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,5),(1,3),(2,4),(3,5),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,5),(1,3),(3,4),(3,5),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(0,5),(2,4),(3,4),(3,5),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(1,2),(1,3),(2,4),(3,4),(3,5)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(1,2),(1,3),(2,4),(3,4),(4,5)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(1,2),(1,3),(2,4),(3,5),(4,5)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(1,2),(1,3),(3,4),(3,5),(4,5)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(1,2),(2,4),(3,4),(3,5),(4,5)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,1),(1,3),(2,4),(3,4),(3,5),(4,5)} 0 2) (h 0 2 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,2),(1,3),(2,4),(3,4)} 3 5) (h 3 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,2),(1,3),(2,4),(3,5)} 3 4) (h 3 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,2),(1,3),(2,4),(4,5)} 3 4) (h 3 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,2),(1,3),(3,4),(3,5)} 2 4) (h 2 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,2),(1,3),(3,4),(4,5)} 2 4) (h 2 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,2),(1,3),(3,5),(4,5)} 2 4) (h 2 4 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,2),(2,4),(3,4),(3,5)} 1 3) (h 1 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,2),(2,4),(3,4),(4,5)} 1 3) (h 1 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,2),(2,4),(3,5),(4,5)} 1 3) (h 1 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,2),(3,4),(3,5),(4,5)} 1 3) (h 1 3 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,3),(2,4),(3,4),(3,5)} 0 1) (h 0 1 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,3),(2,4),(3,4),(4,5)} 0 1) (h 0 1 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,3),(2,4),(3,5),(4,5)} 0 1) (h 0 1 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(1,3),(3,4),(3,5),(4,5)} 0 1) (h 0 1 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(0,5),(2,4),(3,4),(3,5),(4,5)} 0 1) (h 0 1 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(1,2),(1,3),(2,4),(3,4),(3,5)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(1,2),(1,3),(2,4),(3,4),(4,5)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(1,2),(1,3),(2,4),(3,5),(4,5)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(1,2),(1,3),(3,4),(3,5),(4,5)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(1,2),(2,4),(3,4),(3,5),(4,5)} 0 5) (h 0 5 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,2),(1,3),(2,4),(3,4),(3,5),(4,5)} 0 1) (h 0 1 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,5),(1,2),(1,3),(2,4),(3,4),(3,5)} 0 1) (h 0 1 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,5),(1,2),(1,3),(2,4),(3,4),(4,5)} 0 1) (h 0 1 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,5),(1,2),(1,3),(2,4),(3,5),(4,5)} 0 1) (h 0 1 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,5),(1,2),(1,3),(3,4),(3,5),(4,5)} 0 1) (h 0 1 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,5),(1,2),(2,4),(3,4),(3,5),(4,5)} 0 1) (h 0 1 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(0,5),(1,3),(2,4),(3,4),(3,5),(4,5)} 0 1) (h 0 1 (by decide))
  · subst A
    intro h
    exact (by decide : ¬near6 {(1,2),(1,3),(2,4),(3,4),(3,5),(4,5)} 0 1) (h 0 1 (by decide))
#print axioms sixC125_0
end ShapeReduction
