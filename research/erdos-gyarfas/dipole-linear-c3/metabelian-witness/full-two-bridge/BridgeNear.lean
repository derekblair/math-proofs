import BridgeGauge

set_option linter.unusedSimpArgs false
namespace OrderTwoFullSlits
open OrderTwoRecover OrderTwoSlit
variable {F : Type} (A V : Rev F) (phase : Int → F)

theorem near_translation_m1
    (stepA : ∀ k, A.run (phase k)=phase (k+1))
    (stepV : ∀ k, V.run (phase k)=phase (k+(-1)))
    (sep : ∀ i j : Int, -2≤i-j → i-j≤2 → i≠j → phase i≠phase j) :
    FullCycle A A V 8 := by
  have e0 : EdgeFull A A V (L false (phase (0))) (R false (phase (0))) := by exact .idEdge _ _
  have e1 : EdgeFull A A V (R false (phase (0))) (L false (phase (-1))) := by have h : A.run (phase (-1))=phase (0) := stepA (-1); rw [← h]; exact .inv (.marked0 _)
  have e2 : EdgeFull A A V (L false (phase (-1))) (R false (phase (-1))) := by exact .idEdge _ _
  have e3 : EdgeFull A A V (R false (phase (-1))) (L false (phase (-2))) := by have h : A.run (phase (-2))=phase (-1) := stepA (-2); rw [← h]; exact .inv (.marked0 _)
  have e4 : EdgeFull A A V (L false (phase (-2))) (R false (phase (-2))) := by exact .idEdge _ _
  have e5 : EdgeFull A A V (R false (phase (-2))) (L true (phase (-1))) := by have h : V.run (phase (-1))=phase (-2) := stepV (-1); simpa only [h] using EdgeFull.inv (EdgeFull.crossV (A:=A) (B:=A) (V:=V) (phase (-1)))
  have e6 : EdgeFull A A V (L true (phase (-1))) (R true (phase (0))) := by have h : A.run (phase (-1))=phase (0) := stepA (-1); rw [← h]; exact .marked1 _
  have e7 : EdgeFull A A V (R true (phase (0))) (L false (phase (0))) := by exact .inv (.cross0 _)
  have h02 : phase (0) ≠ phase (-1) := sep (0) (-1) (by decide) (by decide) (by decide)
  have h04 : phase (0) ≠ phase (-2) := sep (0) (-2) (by decide) (by decide) (by decide)
  have h13 : phase (0) ≠ phase (-1) := sep (0) (-1) (by decide) (by decide) (by decide)
  have h15 : phase (0) ≠ phase (-2) := sep (0) (-2) (by decide) (by decide) (by decide)
  have h24 : phase (-1) ≠ phase (-2) := sep (-1) (-2) (by decide) (by decide) (by decide)
  have h35 : phase (-1) ≠ phase (-2) := sep (-1) (-2) (by decide) (by decide) (by decide)
  refine ⟨L false (phase (0)),[R false (phase (0)),L false (phase (-1)),R false (phase (-1)),L false (phase (-2)),R false (phase (-2)),L true (phase (-1)),R true (phase (0))],rfl,?_,?_⟩
  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,h02,h04,h13,h15,h24,h35]
  · exact .step e0 (.step e1 (.step e2 (.step e3 (.step e4 (.step e5 (.step e6 (.edge e7)))))))
#print axioms near_translation_m1
theorem near_translation_0
    (stepA : ∀ k, A.run (phase k)=phase (k+1))
    (stepV : ∀ k, V.run (phase k)=phase (k+(0)))
    (sep : ∀ i j : Int, -2≤i-j → i-j≤2 → i≠j → phase i≠phase j) :
    FullCycle A A V 4 := by
  have e0 : EdgeFull A A V (L false (phase (0))) (R false (phase (0))) := by exact .idEdge _ _
  have e1 : EdgeFull A A V (R false (phase (0))) (L true (phase (0))) := by have h : V.run (phase (0))=phase (0) := stepV (0); simpa only [h] using EdgeFull.inv (EdgeFull.crossV (A:=A) (B:=A) (V:=V) (phase (0)))
  have e2 : EdgeFull A A V (L true (phase (0))) (R true (phase (0))) := by exact .idEdge _ _
  have e3 : EdgeFull A A V (R true (phase (0))) (L false (phase (0))) := by exact .inv (.cross0 _)
  refine ⟨L false (phase (0)),[R false (phase (0)),L true (phase (0)),R true (phase (0))],rfl,?_,?_⟩
  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq]
  · exact .step e0 (.step e1 (.step e2 (.edge e3)))
#print axioms near_translation_0
theorem near_translation_1
    (stepA : ∀ k, A.run (phase k)=phase (k+1))
    (stepV : ∀ k, V.run (phase k)=phase (k+(1)))
    (sep : ∀ i j : Int, -2≤i-j → i-j≤2 → i≠j → phase i≠phase j) :
    FullCycle A A V 4 := by
  have e0 : EdgeFull A A V (L false (phase (0))) (R false (phase (0))) := by exact .idEdge _ _
  have e1 : EdgeFull A A V (R false (phase (0))) (L true (phase (-1))) := by have h : V.run (phase (-1))=phase (0) := stepV (-1); simpa only [h] using EdgeFull.inv (EdgeFull.crossV (A:=A) (B:=A) (V:=V) (phase (-1)))
  have e2 : EdgeFull A A V (L true (phase (-1))) (R true (phase (0))) := by have h : A.run (phase (-1))=phase (0) := stepA (-1); rw [← h]; exact .marked1 _
  have e3 : EdgeFull A A V (R true (phase (0))) (L false (phase (0))) := by exact .inv (.cross0 _)
  refine ⟨L false (phase (0)),[R false (phase (0)),L true (phase (-1)),R true (phase (0))],rfl,?_,?_⟩
  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq]
  · exact .step e0 (.step e1 (.step e2 (.edge e3)))
#print axioms near_translation_1
theorem near_translation_2
    (stepA : ∀ k, A.run (phase k)=phase (k+1))
    (stepV : ∀ k, V.run (phase k)=phase (k+(2)))
    (sep : ∀ i j : Int, -2≤i-j → i-j≤2 → i≠j → phase i≠phase j) :
    FullCycle A A V 4 := by
  have e0 : EdgeFull A A V (L false (phase (0))) (R false (phase (1))) := by have h : A.run (phase (0))=phase (1) := stepA (0); rw [← h]; exact .marked0 _
  have e1 : EdgeFull A A V (R false (phase (1))) (L true (phase (-1))) := by have h : V.run (phase (-1))=phase (1) := stepV (-1); simpa only [h] using EdgeFull.inv (EdgeFull.crossV (A:=A) (B:=A) (V:=V) (phase (-1)))
  have e2 : EdgeFull A A V (L true (phase (-1))) (R true (phase (0))) := by have h : A.run (phase (-1))=phase (0) := stepA (-1); rw [← h]; exact .marked1 _
  have e3 : EdgeFull A A V (R true (phase (0))) (L false (phase (0))) := by exact .inv (.cross0 _)
  refine ⟨L false (phase (0)),[R false (phase (1)),L true (phase (-1)),R true (phase (0))],rfl,?_,?_⟩
  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq]
  · exact .step e0 (.step e1 (.step e2 (.edge e3)))
#print axioms near_translation_2
theorem near_translation_3
    (stepA : ∀ k, A.run (phase k)=phase (k+1))
    (stepV : ∀ k, V.run (phase k)=phase (k+(3)))
    (sep : ∀ i j : Int, -2≤i-j → i-j≤2 → i≠j → phase i≠phase j) :
    FullCycle A A V 8 := by
  have e0 : EdgeFull A A V (L false (phase (0))) (R false (phase (0))) := by exact .idEdge _ _
  have e1 : EdgeFull A A V (R false (phase (0))) (L false (phase (-1))) := by have h : A.run (phase (-1))=phase (0) := stepA (-1); rw [← h]; exact .inv (.marked0 _)
  have e2 : EdgeFull A A V (L false (phase (-1))) (R false (phase (-1))) := by exact .idEdge _ _
  have e3 : EdgeFull A A V (R false (phase (-1))) (L false (phase (-2))) := by have h : A.run (phase (-2))=phase (-1) := stepA (-2); rw [← h]; exact .inv (.marked0 _)
  have e4 : EdgeFull A A V (L false (phase (-2))) (R true (phase (-2))) := by exact .cross0 _
  have e5 : EdgeFull A A V (R true (phase (-2))) (L true (phase (-2))) := by exact .inv (.idEdge _ _)
  have e6 : EdgeFull A A V (L true (phase (-2))) (R false (phase (1))) := by have h : V.run (phase (-2))=phase (1) := stepV (-2); simpa only [h] using (EdgeFull.crossV (A:=A) (B:=A) (V:=V) (phase (-2)))
  have e7 : EdgeFull A A V (R false (phase (1))) (L false (phase (0))) := by have h : A.run (phase (0))=phase (1) := stepA (0); rw [← h]; exact .inv (.marked0 _)
  have h02 : phase (0) ≠ phase (-1) := sep (0) (-1) (by decide) (by decide) (by decide)
  have h04 : phase (0) ≠ phase (-2) := sep (0) (-2) (by decide) (by decide) (by decide)
  have h13 : phase (0) ≠ phase (-1) := sep (0) (-1) (by decide) (by decide) (by decide)
  have h17 : phase (0) ≠ phase (1) := sep (0) (1) (by decide) (by decide) (by decide)
  have h24 : phase (-1) ≠ phase (-2) := sep (-1) (-2) (by decide) (by decide) (by decide)
  have h37 : phase (-1) ≠ phase (1) := sep (-1) (1) (by decide) (by decide) (by decide)
  refine ⟨L false (phase (0)),[R false (phase (0)),L false (phase (-1)),R false (phase (-1)),L false (phase (-2)),R true (phase (-2)),L true (phase (-2)),R false (phase (1))],rfl,?_,?_⟩
  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,h02,h04,h13,h17,h24,h37]
  · exact .step e0 (.step e1 (.step e2 (.step e3 (.step e4 (.step e5 (.step e6 (.edge e7)))))))
#print axioms near_translation_3
end OrderTwoFullSlits
