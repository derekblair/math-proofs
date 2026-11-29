import LaurentSupport
set_option linter.unusedSimpArgs false
namespace OrderTwoSlit.General
open OrderTwoRecover
variable {F Q : Type*} [AddCommGroup F] [AddCommGroup Q]
variable (T : F ≃+ F) (P : F →+ Q) (a b : F)
variable (hP : ∀ z, P (T z) = P z)
include hP in
theorem ratio_1_tape (x : F) (hret : T.symm (x) + ((-1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (1 : ℤ) • (b)) = x)
    (he : P b=P a+P a) (hn : P a ≠ 0) (hn2 : P a+P a ≠ 0) :
    HasCycle (affine T a) (affine T b) 8 := by
  have hPi (z : F) : P (T.symm z)=P z := (hP (T.symm z)).symm.trans (congrArg P (T.apply_symm_apply z))
  let v0 : F := x + (0)
  let v1 : F := x + (0)
  let v2 : F := T.symm (x) + ((-1 : ℤ) • (T.symm (a)))
  let v3 : F := T.symm (x) + ((-1 : ℤ) • (T.symm (a)))
  let v4 : F := T.symm (T.symm (x)) + ((-1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (T.symm (a)))
  let v5 : F := T.symm (T.symm (x)) + ((-1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (T.symm (a)))
  let v6 : F := T.symm (T.symm (x)) + ((-1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (T.symm (a)))
  let v7 : F := T.symm (x) + ((-1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (1 : ℤ) • (b))
  let v8 : F := T.symm (x) + ((-1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (1 : ℤ) • (b))
  have e0 : Edge (affine T a) (affine T b) (L false v0) (R false v1) := by
    have h : v1=v0 := rfl
    rw [h]
    exact Edge.idEdge _ v0
  have e1 : Edge (affine T a) (affine T b) (R false v1) (L false v2) := by
    have h : T v2+a=v1 := by simp only [v2,v1,map_add,map_neg,map_zsmul,map_zero,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply] <;> abel
    rw [← h]
    exact Edge.inv (Edge.marked0 v2)
  have e2 : Edge (affine T a) (affine T b) (L false v2) (R false v3) := by
    have h : v3=v2 := rfl
    rw [h]
    exact Edge.idEdge _ v2
  have e3 : Edge (affine T a) (affine T b) (R false v3) (L false v4) := by
    have h : T v4+a=v3 := by simp only [v4,v3,map_add,map_neg,map_zsmul,map_zero,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply] <;> abel
    rw [← h]
    exact Edge.inv (Edge.marked0 v4)
  have e4 : Edge (affine T a) (affine T b) (L false v4) (R true v5) := by
    have h : v5=v4 := rfl
    rw [h]
    exact Edge.cross0 v4
  have e5 : Edge (affine T a) (affine T b) (R true v5) (L true v6) := by
    have h : v6=v5 := rfl
    rw [h]
    exact Edge.inv (Edge.idEdge _ v5)
  have e6 : Edge (affine T a) (affine T b) (L true v6) (R true v7) := by
    have h : T v6+b=v7 := by simp only [v6,v7,map_add,map_neg,map_zsmul,map_zero,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply] <;> abel
    rw [← h]
    exact Edge.marked1 v6
  have e7 : Edge (affine T a) (affine T b) (R true v7) (L false v8) := by
    have h : v8=v7 := rfl
    rw [h]
    exact Edge.inv (Edge.cross0 v7)
  have d0_2 : v0 ≠ v2 := by
    intro e
    apply hn
    calc
      P a = P v0-P v2 := by simp only [v0,v2,map_add,map_zsmul,map_zero,hP,hPi,he] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P e)
  have d0_4 : v0 ≠ v4 := by
    intro e
    apply hn2
    calc
      P a+P a = P v0-P v4 := by simp only [v0,v4,map_add,map_zsmul,map_zero,hP,hPi,he] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P e)
  have d1_3 : v1 ≠ v3 := by
    intro e
    apply hn
    calc
      P a = P v1-P v3 := by simp only [v1,v3,map_add,map_zsmul,map_zero,hP,hPi,he] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P e)
  have d2_4 : v2 ≠ v4 := by
    intro e
    apply hn
    calc
      P a = P v2-P v4 := by simp only [v2,v4,map_add,map_zsmul,map_zero,hP,hPi,he] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P e)
  have d5_7 : v5 ≠ v7 := by
    intro e
    apply hn2
    calc
      P a+P a = P v7-P v5 := by simp only [v5,v7,map_add,map_zsmul,map_zero,hP,hPi,he] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P e.symm)
  refine ⟨L false v0,[R false v1,L false v2,R false v3,L false v4,R true v5,L true v6,R true v7],rfl,?_,?_⟩
  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,d0_2,d0_4,d1_3,d2_4,d5_7]
  · have h0 : v8=v0 := by simpa only [v8,v0,add_zero] using hret
    have ef : Edge (affine T a) (affine T b) (R true v7) (L false v0) := by rw [← h0]; exact e7
    exact .step e0 (.step e1 (.step e2 (.step e3 (.step e4 (.step e5 (.step e6 (.edge ef)))))))

include hP in
theorem ratio_2_tape (x : F) (hret : T (x) + ((-1 : ℤ) • (T (a)) + (1 : ℤ) • (b) + (1 : ℤ) • (T (b))) = x)
    (he : P a=P b+P b) (hn : P b ≠ 0) (hn2 : P b+P b ≠ 0) :
    HasCycle (affine T a) (affine T b) 8 := by
  have hPi (z : F) : P (T.symm z)=P z := (hP (T.symm z)).symm.trans (congrArg P (T.apply_symm_apply z))
  let v0 : F := x + (0)
  let v1 : F := x + (0)
  let v2 : F := T.symm (x) + ((-1 : ℤ) • (T.symm (a)))
  let v3 : F := T.symm (x) + ((-1 : ℤ) • (T.symm (a)))
  let v4 : F := T.symm (x) + ((-1 : ℤ) • (T.symm (a)))
  let v5 : F := x + ((-1 : ℤ) • (a) + (1 : ℤ) • (b))
  let v6 : F := x + ((-1 : ℤ) • (a) + (1 : ℤ) • (b))
  let v7 : F := T (x) + ((-1 : ℤ) • (T (a)) + (1 : ℤ) • (b) + (1 : ℤ) • (T (b)))
  let v8 : F := T (x) + ((-1 : ℤ) • (T (a)) + (1 : ℤ) • (b) + (1 : ℤ) • (T (b)))
  have e0 : Edge (affine T a) (affine T b) (L false v0) (R false v1) := by
    have h : v1=v0 := rfl
    rw [h]
    exact Edge.idEdge _ v0
  have e1 : Edge (affine T a) (affine T b) (R false v1) (L false v2) := by
    have h : T v2+a=v1 := by simp only [v2,v1,map_add,map_neg,map_zsmul,map_zero,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply] <;> abel
    rw [← h]
    exact Edge.inv (Edge.marked0 v2)
  have e2 : Edge (affine T a) (affine T b) (L false v2) (R true v3) := by
    have h : v3=v2 := rfl
    rw [h]
    exact Edge.cross0 v2
  have e3 : Edge (affine T a) (affine T b) (R true v3) (L true v4) := by
    have h : v4=v3 := rfl
    rw [h]
    exact Edge.inv (Edge.idEdge _ v3)
  have e4 : Edge (affine T a) (affine T b) (L true v4) (R true v5) := by
    have h : T v4+b=v5 := by simp only [v4,v5,map_add,map_neg,map_zsmul,map_zero,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply] <;> abel
    rw [← h]
    exact Edge.marked1 v4
  have e5 : Edge (affine T a) (affine T b) (R true v5) (L true v6) := by
    have h : v6=v5 := rfl
    rw [h]
    exact Edge.inv (Edge.idEdge _ v5)
  have e6 : Edge (affine T a) (affine T b) (L true v6) (R true v7) := by
    have h : T v6+b=v7 := by simp only [v6,v7,map_add,map_neg,map_zsmul,map_zero,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply] <;> abel
    rw [← h]
    exact Edge.marked1 v6
  have e7 : Edge (affine T a) (affine T b) (R true v7) (L false v8) := by
    have h : v8=v7 := rfl
    rw [h]
    exact Edge.inv (Edge.cross0 v7)
  have d0_2 : v0 ≠ v2 := by
    intro e
    apply hn2
    calc
      P b+P b = P v0-P v2 := by simp only [v0,v2,map_add,map_zsmul,map_zero,hP,hPi,he] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P e)
  have d3_5 : v3 ≠ v5 := by
    intro e
    apply hn
    calc
      P b = P v5-P v3 := by simp only [v3,v5,map_add,map_zsmul,map_zero,hP,hPi,he] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P e.symm)
  have d3_7 : v3 ≠ v7 := by
    intro e
    apply hn2
    calc
      P b+P b = P v7-P v3 := by simp only [v3,v7,map_add,map_zsmul,map_zero,hP,hPi,he] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P e.symm)
  have d4_6 : v4 ≠ v6 := by
    intro e
    apply hn
    calc
      P b = P v6-P v4 := by simp only [v4,v6,map_add,map_zsmul,map_zero,hP,hPi,he] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P e.symm)
  have d5_7 : v5 ≠ v7 := by
    intro e
    apply hn
    calc
      P b = P v7-P v5 := by simp only [v5,v7,map_add,map_zsmul,map_zero,hP,hPi,he] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P e.symm)
  refine ⟨L false v0,[R false v1,L false v2,R true v3,L true v4,R true v5,L true v6,R true v7],rfl,?_,?_⟩
  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,d0_2,d3_5,d3_7,d4_6,d5_7]
  · have h0 : v8=v0 := by simpa only [v8,v0,add_zero] using hret
    have ef : Edge (affine T a) (affine T b) (R true v7) (L false v0) := by rw [← h0]; exact e7
    exact .step e0 (.step e1 (.step e2 (.step e3 (.step e4 (.step e5 (.step e6 (.edge ef)))))))

#print axioms ratio_1_tape
#print axioms ratio_2_tape
end OrderTwoSlit.General
