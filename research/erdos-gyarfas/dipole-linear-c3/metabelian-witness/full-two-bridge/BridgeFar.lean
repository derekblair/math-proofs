import BridgeNear

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace OrderTwoFullSlits
open OrderTwoRecover OrderTwoSlit
variable {F : Type} (A V : Rev F) (phase : ℤ → F)

theorem far_translation
    (c : ℤ)
    (stepA : ∀ k, A.run (phase k)=phase (k+1))
    (stepV : ∀ k, V.run (phase k)=phase (k+c))
    (sep : ∀ i j : ℤ, -3 ≤ i-j → i-j ≤ 3 → i≠j → phase i≠phase j)
    (shift : ∀ k i j, phase i=phase j → phase (k+i)=phase (k+j))
    (far : ∀ k : ℤ, -1≤k → k≤3 → phase c≠phase k) :
    FullCycle A A V 16 := by
  have e0 : EdgeFull A A V (L false (phase (0))) (R false (phase (0))) := by exact .idEdge _ _
  have e1 : EdgeFull A A V (R false (phase (0))) (L false (phase (-1))) := by have h : A.run (phase (-1))=phase (0) := (stepA (-1)).trans (congrArg phase (by omega)); rw [← h]; exact .inv (.marked0 _)
  have e2 : EdgeFull A A V (L false (phase (-1))) (R false (phase (-1))) := by exact .idEdge _ _
  have e3 : EdgeFull A A V (R false (phase (-1))) (L false (phase (-2))) := by have h : A.run (phase (-2))=phase (-1) := (stepA (-2)).trans (congrArg phase (by omega)); rw [← h]; exact .inv (.marked0 _)
  have e4 : EdgeFull A A V (L false (phase (-2))) (R true (phase (-2))) := by exact .cross0 _
  have e5 : EdgeFull A A V (R true (phase (-2))) (L true (phase (-3))) := by have h : A.run (phase (-3))=phase (-2) := (stepA (-3)).trans (congrArg phase (by omega)); rw [← h]; exact .inv (.marked1 _)
  have e6 : EdgeFull A A V (L true (phase (-3))) (R false (phase ((-3)+c))) := by have h : V.run (phase (-3))=phase ((-3)+c) := (stepV (-3)).trans (congrArg phase (by omega)); rw [← h]; exact .crossV _
  have e7 : EdgeFull A A V (R false (phase ((-3)+c))) (L false (phase ((-3)+c))) := by exact .inv (.idEdge _ _)
  have e8 : EdgeFull A A V (L false (phase ((-3)+c))) (R false (phase ((-2)+c))) := by have h : A.run (phase ((-3)+c))=phase ((-2)+c) := (stepA ((-3)+c)).trans (congrArg phase (by omega)); rw [← h]; exact .marked0 _
  have e9 : EdgeFull A A V (R false (phase ((-2)+c))) (L false (phase ((-2)+c))) := by exact .inv (.idEdge _ _)
  have e10 : EdgeFull A A V (L false (phase ((-2)+c))) (R false (phase ((-1)+c))) := by have h : A.run (phase ((-2)+c))=phase ((-1)+c) := (stepA ((-2)+c)).trans (congrArg phase (by omega)); rw [← h]; exact .marked0 _
  have e11 : EdgeFull A A V (R false (phase ((-1)+c))) (L false (phase ((-1)+c))) := by exact .inv (.idEdge _ _)
  have e12 : EdgeFull A A V (L false (phase ((-1)+c))) (R false (phase (c))) := by have h : A.run (phase ((-1)+c))=phase (c) := (stepA ((-1)+c)).trans (congrArg phase (by omega)); rw [← h]; exact .marked0 _
  have e13 : EdgeFull A A V (R false (phase (c))) (L true (phase (0))) := by have h : V.run (phase (0))=phase (c) := (stepV (0)).trans (congrArg phase (by omega)); rw [← h]; exact .inv (.crossV _)
  have e14 : EdgeFull A A V (L true (phase (0))) (R true (phase (0))) := by exact .idEdge _ _
  have e15 : EdgeFull A A V (R true (phase (0))) (L false (phase (0))) := by exact .inv (.cross0 _)
  have h0_2 : phase (0) ≠ phase (-1) := sep (0) (-1) (by omega) (by omega) (by omega)
  have h0_4 : phase (0) ≠ phase (-2) := sep (0) (-2) (by omega) (by omega) (by omega)
  have h0_8 : phase (0) ≠ phase ((-3)+c) := by
    intro eq; apply far (3) (by omega) (by omega)
    have h := shift (3) (0) ((-3)+c) eq
    exact (congrArg phase (by omega : c=(3)+((-3)+c))).trans (h.symm.trans (congrArg phase (by omega : (3:ℤ)+(0)=(3))))
  have h0_10 : phase (0) ≠ phase ((-2)+c) := by
    intro eq; apply far (2) (by omega) (by omega)
    have h := shift (2) (0) ((-2)+c) eq
    exact (congrArg phase (by omega : c=(2)+((-2)+c))).trans (h.symm.trans (congrArg phase (by omega : (2:ℤ)+(0)=(2))))
  have h0_12 : phase (0) ≠ phase ((-1)+c) := by
    intro eq; apply far (1) (by omega) (by omega)
    have h := shift (1) (0) ((-1)+c) eq
    exact (congrArg phase (by omega : c=(1)+((-1)+c))).trans (h.symm.trans (congrArg phase (by omega : (1:ℤ)+(0)=(1))))
  have h1_3 : phase (0) ≠ phase (-1) := sep (0) (-1) (by omega) (by omega) (by omega)
  have h1_7 : phase (0) ≠ phase ((-3)+c) := by
    intro eq; apply far (3) (by omega) (by omega)
    have h := shift (3) (0) ((-3)+c) eq
    exact (congrArg phase (by omega : c=(3)+((-3)+c))).trans (h.symm.trans (congrArg phase (by omega : (3:ℤ)+(0)=(3))))
  have h1_9 : phase (0) ≠ phase ((-2)+c) := by
    intro eq; apply far (2) (by omega) (by omega)
    have h := shift (2) (0) ((-2)+c) eq
    exact (congrArg phase (by omega : c=(2)+((-2)+c))).trans (h.symm.trans (congrArg phase (by omega : (2:ℤ)+(0)=(2))))
  have h1_11 : phase (0) ≠ phase ((-1)+c) := by
    intro eq; apply far (1) (by omega) (by omega)
    have h := shift (1) (0) ((-1)+c) eq
    exact (congrArg phase (by omega : c=(1)+((-1)+c))).trans (h.symm.trans (congrArg phase (by omega : (1:ℤ)+(0)=(1))))
  have h1_13 : phase (0) ≠ phase (c) := by
    intro eq; apply far (0) (by omega) (by omega)
    have h := shift (0) (0) (c) eq
    exact (congrArg phase (by omega : c=(0)+(c))).trans (h.symm.trans (congrArg phase (by omega : (0:ℤ)+(0)=(0))))
  have h2_4 : phase (-1) ≠ phase (-2) := sep (-1) (-2) (by omega) (by omega) (by omega)
  have h2_8 : phase (-1) ≠ phase ((-3)+c) := by
    intro eq; apply far (2) (by omega) (by omega)
    have h := shift (3) (-1) ((-3)+c) eq
    exact (congrArg phase (by omega : c=(3)+((-3)+c))).trans (h.symm.trans (congrArg phase (by omega : (3:ℤ)+(-1)=(2))))
  have h2_10 : phase (-1) ≠ phase ((-2)+c) := by
    intro eq; apply far (1) (by omega) (by omega)
    have h := shift (2) (-1) ((-2)+c) eq
    exact (congrArg phase (by omega : c=(2)+((-2)+c))).trans (h.symm.trans (congrArg phase (by omega : (2:ℤ)+(-1)=(1))))
  have h2_12 : phase (-1) ≠ phase ((-1)+c) := by
    intro eq; apply far (0) (by omega) (by omega)
    have h := shift (1) (-1) ((-1)+c) eq
    exact (congrArg phase (by omega : c=(1)+((-1)+c))).trans (h.symm.trans (congrArg phase (by omega : (1:ℤ)+(-1)=(0))))
  have h3_7 : phase (-1) ≠ phase ((-3)+c) := by
    intro eq; apply far (2) (by omega) (by omega)
    have h := shift (3) (-1) ((-3)+c) eq
    exact (congrArg phase (by omega : c=(3)+((-3)+c))).trans (h.symm.trans (congrArg phase (by omega : (3:ℤ)+(-1)=(2))))
  have h3_9 : phase (-1) ≠ phase ((-2)+c) := by
    intro eq; apply far (1) (by omega) (by omega)
    have h := shift (2) (-1) ((-2)+c) eq
    exact (congrArg phase (by omega : c=(2)+((-2)+c))).trans (h.symm.trans (congrArg phase (by omega : (2:ℤ)+(-1)=(1))))
  have h3_11 : phase (-1) ≠ phase ((-1)+c) := by
    intro eq; apply far (0) (by omega) (by omega)
    have h := shift (1) (-1) ((-1)+c) eq
    exact (congrArg phase (by omega : c=(1)+((-1)+c))).trans (h.symm.trans (congrArg phase (by omega : (1:ℤ)+(-1)=(0))))
  have h3_13 : phase (-1) ≠ phase (c) := by
    intro eq; apply far (-1) (by omega) (by omega)
    have h := shift (0) (-1) (c) eq
    exact (congrArg phase (by omega : c=(0)+(c))).trans (h.symm.trans (congrArg phase (by omega : (0:ℤ)+(-1)=(-1))))
  have h4_8 : phase (-2) ≠ phase ((-3)+c) := by
    intro eq; apply far (1) (by omega) (by omega)
    have h := shift (3) (-2) ((-3)+c) eq
    exact (congrArg phase (by omega : c=(3)+((-3)+c))).trans (h.symm.trans (congrArg phase (by omega : (3:ℤ)+(-2)=(1))))
  have h4_10 : phase (-2) ≠ phase ((-2)+c) := by
    intro eq; apply far (0) (by omega) (by omega)
    have h := shift (2) (-2) ((-2)+c) eq
    exact (congrArg phase (by omega : c=(2)+((-2)+c))).trans (h.symm.trans (congrArg phase (by omega : (2:ℤ)+(-2)=(0))))
  have h4_12 : phase (-2) ≠ phase ((-1)+c) := by
    intro eq; apply far (-1) (by omega) (by omega)
    have h := shift (1) (-2) ((-1)+c) eq
    exact (congrArg phase (by omega : c=(1)+((-1)+c))).trans (h.symm.trans (congrArg phase (by omega : (1:ℤ)+(-2)=(-1))))
  have h5_15 : phase (-2) ≠ phase (0) := sep (-2) (0) (by omega) (by omega) (by omega)
  have h6_14 : phase (-3) ≠ phase (0) := sep (-3) (0) (by omega) (by omega) (by omega)
  have h7_9 : phase ((-3)+c) ≠ phase ((-2)+c) := sep ((-3)+c) ((-2)+c) (by omega) (by omega) (by omega)
  have h7_11 : phase ((-3)+c) ≠ phase ((-1)+c) := sep ((-3)+c) ((-1)+c) (by omega) (by omega) (by omega)
  have h7_13 : phase ((-3)+c) ≠ phase (c) := sep ((-3)+c) (c) (by omega) (by omega) (by omega)
  have h8_10 : phase ((-3)+c) ≠ phase ((-2)+c) := sep ((-3)+c) ((-2)+c) (by omega) (by omega) (by omega)
  have h8_12 : phase ((-3)+c) ≠ phase ((-1)+c) := sep ((-3)+c) ((-1)+c) (by omega) (by omega) (by omega)
  have h9_11 : phase ((-2)+c) ≠ phase ((-1)+c) := sep ((-2)+c) ((-1)+c) (by omega) (by omega) (by omega)
  have h9_13 : phase ((-2)+c) ≠ phase (c) := sep ((-2)+c) (c) (by omega) (by omega) (by omega)
  have h10_12 : phase ((-2)+c) ≠ phase ((-1)+c) := sep ((-2)+c) ((-1)+c) (by omega) (by omega) (by omega)
  have h11_13 : phase ((-1)+c) ≠ phase (c) := sep ((-1)+c) (c) (by omega) (by omega) (by omega)
  refine ⟨L false (phase (0)),[R false (phase (0)),L false (phase (-1)),R false (phase (-1)),L false (phase (-2)),R true (phase (-2)),L true (phase (-3)),R false (phase ((-3)+c)),L false (phase ((-3)+c)),R false (phase ((-2)+c)),L false (phase ((-2)+c)),R false (phase ((-1)+c)),L false (phase ((-1)+c)),R false (phase (c)),L true (phase (0)),R true (phase (0))],rfl,?_,?_⟩
  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,h0_2,h0_4,h0_8,h0_10,h0_12,h1_3,h1_7,h1_9,h1_11,h1_13,h2_4,h2_8,h2_10,h2_12,h3_7,h3_9,h3_11,h3_13,h4_8,h4_10,h4_12,h5_15,h6_14,h7_9,h7_11,h7_13,h8_10,h8_12,h9_11,h9_13,h10_12,h11_13]
  · exact .step e0 (.step e1 (.step e2 (.step e3 (.step e4 (.step e5 (.step e6 (.step e7 (.step e8 (.step e9 (.step e10 (.step e11 (.step e12 (.step e13 (.step e14 (.edge e15)))))))))))))))

theorem translation_chart_dyadic (c : ℤ)
    (stepA : ∀ k, A.run (phase k)=phase (k+1))
    (stepV : ∀ k, V.run (phase k)=phase (k+c))
    (sep : ∀ i j : ℤ, -3 ≤ i-j → i-j ≤ 3 → i≠j → phase i≠phase j)
    (shift : ∀ k i j, phase i=phase j → phase (k+i)=phase (k+j)) :
    FullCycle A A V 4 ∨ FullCycle A A V 8 ∨ FullCycle A A V 16 := by
  classical
  let nearSep : ∀ i j : Int, -2≤i-j → i-j≤2 → i≠j → phase i≠phase j :=
    fun i j lo hi h => sep i j (by omega) (by omega) h
  have adjust (j : ℤ) (hj : phase c=phase j) (k : ℤ) :
      V.run (phase k)=phase (k+j) := (stepV k).trans (shift k c j hj)
  by_cases far : ∀ j : ℤ, -1≤j → j≤3 → phase c≠phase j
  · exact Or.inr (Or.inr (far_translation A V phase c stepA stepV sep shift far))
  · push_neg at far
    obtain ⟨j,lo,hi,hj⟩ := far
    have H : j = -1 ∨ j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases H with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl (near_translation_m1 A V phase stepA (adjust _ hj) nearSep))
    · exact Or.inl (near_translation_0 A V phase stepA (adjust _ hj) nearSep)
    · exact Or.inl (near_translation_1 A V phase stepA (adjust _ hj) nearSep)
    · exact Or.inl (near_translation_2 A V phase stepA (adjust _ hj) nearSep)
    · exact Or.inr (Or.inl (near_translation_3 A V phase stepA (adjust _ hj) nearSep))

#print axioms far_translation
#print axioms translation_chart_dyadic
end OrderTwoFullSlits
