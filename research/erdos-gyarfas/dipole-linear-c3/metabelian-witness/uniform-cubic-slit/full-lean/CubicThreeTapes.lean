import CubicRatioActual
import CubicProjectionArithmetic
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace OrderTwoSlit
open OrderTwoRecover
variable {F Q : Type*} [AddCommGroup F] [AddCommGroup Q]
variable (T : F ≃+ F) (P : F →+ Q) (a e : F)
variable (ha : T a = a+e) (he : T e = e)
variable (pe : P e = 0) (o3 : (3 : ℤ) • e = 0) (en : e ≠ 0)
variable (sep : ∀ k : ℤ, 0 < |k| → |k| ≤ 3 → k • P a ≠ 0)

include ha he pe o3 en sep in
theorem opposite_three_tape_0 : HasCycle (affine T a) (affine T (-a + (0 : ℤ) • e)) 16 := by
  let v0 : F := (0 : ℤ) • a + (0 : ℤ) • e
  let v1 : F := (0 : ℤ) • a + (0 : ℤ) • e
  let v2 : F := (-1 : ℤ) • a + (1 : ℤ) • e
  let v3 : F := (-1 : ℤ) • a + (1 : ℤ) • e
  let v4 : F := (-2 : ℤ) • a + (3 : ℤ) • e
  let v5 : F := (-2 : ℤ) • a + (3 : ℤ) • e
  let v6 : F := (-3 : ℤ) • a + (6 : ℤ) • e
  let v7 : F := (-3 : ℤ) • a + (6 : ℤ) • e
  let v8 : F := (-2 : ℤ) • a + (8 : ℤ) • e
  let v9 : F := (-2 : ℤ) • a + (8 : ℤ) • e
  let v10 : F := (-2 : ℤ) • a + (8 : ℤ) • e
  let v11 : F := (-1 : ℤ) • a + (6 : ℤ) • e
  let v12 : F := (-1 : ℤ) • a + (6 : ℤ) • e
  let v13 : F := (-1 : ℤ) • a + (6 : ℤ) • e
  let v14 : F := (0 : ℤ) • a + (6 : ℤ) • e
  let v15 : F := (0 : ℤ) • a + (6 : ℤ) • e
  let v16 : F := (0 : ℤ) • a + (6 : ℤ) • e
  have vret : v16 = v0 := by simp only [v16,v0,zero_zsmul,zero_add] <;> rw [mod_three_smul e o3 (6)] <;> change (0 : ℤ) • e = 0 <;> simp
  have e0 : Edge (affine T a) (affine T (-a + (0 : ℤ) • e)) (L false v0) (R false v1) := by
    have eq : v1=v0 := rfl
    rw [eq]
    exact Edge.idEdge _ v0
  have e1 : Edge (affine T a) (affine T (-a + (0 : ℤ) • e)) (R false v1) (L false v2) := by
    have eq : T v2+a=v1 := by simp only [v2,v1,map_zero,map_add,map_zsmul,ha,he,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← eq]
    exact Edge.inv (Edge.marked0 v2)
  have e2 : Edge (affine T a) (affine T (-a + (0 : ℤ) • e)) (L false v2) (R false v3) := by
    have eq : v3=v2 := rfl
    rw [eq]
    exact Edge.idEdge _ v2
  have e3 : Edge (affine T a) (affine T (-a + (0 : ℤ) • e)) (R false v3) (L false v4) := by
    have eq : T v4+a=v3 := by simp only [v4,v3,map_zero,map_add,map_zsmul,ha,he,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← eq]
    exact Edge.inv (Edge.marked0 v4)
  have e4 : Edge (affine T a) (affine T (-a + (0 : ℤ) • e)) (L false v4) (R false v5) := by
    have eq : v5=v4 := rfl
    rw [eq]
    exact Edge.idEdge _ v4
  have e5 : Edge (affine T a) (affine T (-a + (0 : ℤ) • e)) (R false v5) (L false v6) := by
    have eq : T v6+a=v5 := by simp only [v6,v5,map_zero,map_add,map_zsmul,ha,he,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← eq]
    exact Edge.inv (Edge.marked0 v6)
  have e6 : Edge (affine T a) (affine T (-a + (0 : ℤ) • e)) (L false v6) (R true v7) := by
    have eq : v7=v6 := rfl
    rw [eq]
    exact Edge.cross0 v6
  have e7 : Edge (affine T a) (affine T (-a + (0 : ℤ) • e)) (R true v7) (L true v8) := by
    have eq : T v8+(-a + (0 : ℤ) • e)=v7 := by simp only [v8,v7,map_zero,map_add,map_zsmul,ha,he,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← eq]
    exact Edge.inv (Edge.marked1 v8)
  have e8 : Edge (affine T a) (affine T (-a + (0 : ℤ) • e)) (L true v8) (R true v9) := by
    have eq : v9=v8 := rfl
    rw [eq]
    exact Edge.idEdge _ v8
  have e9 : Edge (affine T a) (affine T (-a + (0 : ℤ) • e)) (R true v9) (L false v10) := by
    have eq : v10=v9 := rfl
    rw [eq]
    exact Edge.inv (Edge.cross0 v9)
  have e10 : Edge (affine T a) (affine T (-a + (0 : ℤ) • e)) (L false v10) (R false v11) := by
    have eq : T v10+a=v11 := by simp only [v10,v11,map_zero,map_add,map_zsmul,ha,he,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← eq]
    exact Edge.marked0 v10
  have e11 : Edge (affine T a) (affine T (-a + (0 : ℤ) • e)) (R false v11) (L false v12) := by
    have eq : v12=v11 := rfl
    rw [eq]
    exact Edge.inv (Edge.idEdge _ v11)
  have e12 : Edge (affine T a) (affine T (-a + (0 : ℤ) • e)) (L false v12) (R true v13) := by
    have eq : v13=v12 := rfl
    rw [eq]
    exact Edge.cross0 v12
  have e13 : Edge (affine T a) (affine T (-a + (0 : ℤ) • e)) (R true v13) (L true v14) := by
    have eq : T v14+(-a + (0 : ℤ) • e)=v13 := by simp only [v14,v13,map_zero,map_add,map_zsmul,ha,he,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← eq]
    exact Edge.inv (Edge.marked1 v14)
  have e14 : Edge (affine T a) (affine T (-a + (0 : ℤ) • e)) (L true v14) (R true v15) := by
    have eq : v15=v14 := rfl
    rw [eq]
    exact Edge.idEdge _ v14
  have e15 : Edge (affine T a) (affine T (-a + (0 : ℤ) • e)) (R true v15) (L false v16) := by
    have eq : v16=v15 := rfl
    rw [eq]
    exact Edge.inv (Edge.cross0 v15)
  have d0_2 : v0 ≠ v2 := by
    intro eq
    apply sep (1) (by decide) (by decide)
    calc
      _ = P v0-P v2 := by simp only [v0,v2,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d0_4 : v0 ≠ v4 := by
    intro eq
    apply sep (2) (by decide) (by decide)
    calc
      _ = P v0-P v4 := by simp only [v0,v4,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d0_6 : v0 ≠ v6 := by
    intro eq
    apply sep (3) (by decide) (by decide)
    calc
      _ = P v0-P v6 := by simp only [v0,v6,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d0_10 : v0 ≠ v10 := by
    intro eq
    apply sep (2) (by decide) (by decide)
    calc
      _ = P v0-P v10 := by simp only [v0,v10,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d0_12 : v0 ≠ v12 := by
    intro eq
    apply sep (1) (by decide) (by decide)
    calc
      _ = P v0-P v12 := by simp only [v0,v12,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d1_3 : v1 ≠ v3 := by
    intro eq
    apply sep (1) (by decide) (by decide)
    calc
      _ = P v1-P v3 := by simp only [v1,v3,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d1_5 : v1 ≠ v5 := by
    intro eq
    apply sep (2) (by decide) (by decide)
    calc
      _ = P v1-P v5 := by simp only [v1,v5,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d1_11 : v1 ≠ v11 := by
    intro eq
    apply sep (1) (by decide) (by decide)
    calc
      _ = P v1-P v11 := by simp only [v1,v11,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d2_4 : v2 ≠ v4 := by
    intro eq
    apply sep (1) (by decide) (by decide)
    calc
      _ = P v2-P v4 := by simp only [v2,v4,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d2_6 : v2 ≠ v6 := by
    intro eq
    apply sep (2) (by decide) (by decide)
    calc
      _ = P v2-P v6 := by simp only [v2,v6,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d2_10 : v2 ≠ v10 := by
    intro eq
    apply sep (1) (by decide) (by decide)
    calc
      _ = P v2-P v10 := by simp only [v2,v10,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d2_12 : v2 ≠ v12 := by
    intro eq
    apply nonzero_residue_smul o3 en (i:=(-5)) (by decide)
    calc
      _ = v2-v12 := by simp only [v2,v12,zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := sub_eq_zero.mpr eq
  have d3_5 : v3 ≠ v5 := by
    intro eq
    apply sep (1) (by decide) (by decide)
    calc
      _ = P v3-P v5 := by simp only [v3,v5,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d3_11 : v3 ≠ v11 := by
    intro eq
    apply nonzero_residue_smul o3 en (i:=(-5)) (by decide)
    calc
      _ = v3-v11 := by simp only [v3,v11,zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := sub_eq_zero.mpr eq
  have d4_6 : v4 ≠ v6 := by
    intro eq
    apply sep (1) (by decide) (by decide)
    calc
      _ = P v4-P v6 := by simp only [v4,v6,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d4_10 : v4 ≠ v10 := by
    intro eq
    apply nonzero_residue_smul o3 en (i:=(-5)) (by decide)
    calc
      _ = v4-v10 := by simp only [v4,v10,zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := sub_eq_zero.mpr eq
  have d4_12 : v4 ≠ v12 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v4-P v12 := by simp only [v4,v12,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d5_11 : v5 ≠ v11 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v5-P v11 := by simp only [v5,v11,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d6_10 : v6 ≠ v10 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v6-P v10 := by simp only [v6,v10,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d6_12 : v6 ≠ v12 := by
    intro eq
    apply sep (-2) (by decide) (by decide)
    calc
      _ = P v6-P v12 := by simp only [v6,v12,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d7_9 : v7 ≠ v9 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v7-P v9 := by simp only [v7,v9,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d7_13 : v7 ≠ v13 := by
    intro eq
    apply sep (-2) (by decide) (by decide)
    calc
      _ = P v7-P v13 := by simp only [v7,v13,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d7_15 : v7 ≠ v15 := by
    intro eq
    apply sep (-3) (by decide) (by decide)
    calc
      _ = P v7-P v15 := by simp only [v7,v15,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d8_14 : v8 ≠ v14 := by
    intro eq
    apply sep (-2) (by decide) (by decide)
    calc
      _ = P v8-P v14 := by simp only [v8,v14,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d9_13 : v9 ≠ v13 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v9-P v13 := by simp only [v9,v13,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d9_15 : v9 ≠ v15 := by
    intro eq
    apply sep (-2) (by decide) (by decide)
    calc
      _ = P v9-P v15 := by simp only [v9,v15,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d10_12 : v10 ≠ v12 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v10-P v12 := by simp only [v10,v12,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d13_15 : v13 ≠ v15 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v13-P v15 := by simp only [v13,v15,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  refine ⟨L false v0,[R false v1,L false v2,R false v3,L false v4,R false v5,L false v6,R true v7,L true v8,R true v9,L false v10,R false v11,L false v12,R true v13,L true v14,R true v15],rfl,?_,?_⟩
  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,d0_2,d0_4,d0_6,d0_10,d0_12,d1_3,d1_5,d1_11,d2_4,d2_6,d2_10,d2_12,d3_5,d3_11,d4_6,d4_10,d4_12,d5_11,d6_10,d6_12,d7_9,d7_13,d7_15,d8_14,d9_13,d9_15,d10_12,d13_15]
  · have ef : Edge (affine T a) (affine T (-a + (0 : ℤ) • e)) (R true v15) (L false v0) := by rw [← vret]; exact e15
    exact .step e0 (.step e1 (.step e2 (.step e3 (.step e4 (.step e5 (.step e6 (.step e7 (.step e8 (.step e9 (.step e10 (.step e11 (.step e12 (.step e13 (.step e14 (.edge ef)))))))))))))))
#print axioms opposite_three_tape_0

include ha he pe o3 en sep in
theorem opposite_three_tape_1 : HasCycle (affine T a) (affine T (-a + (1 : ℤ) • e)) 16 := by
  let v0 : F := (0 : ℤ) • a + (0 : ℤ) • e
  let v1 : F := (0 : ℤ) • a + (0 : ℤ) • e
  let v2 : F := (-1 : ℤ) • a + (1 : ℤ) • e
  let v3 : F := (-1 : ℤ) • a + (1 : ℤ) • e
  let v4 : F := (-2 : ℤ) • a + (3 : ℤ) • e
  let v5 : F := (-2 : ℤ) • a + (3 : ℤ) • e
  let v6 : F := (-1 : ℤ) • a + (3 : ℤ) • e
  let v7 : F := (-1 : ℤ) • a + (3 : ℤ) • e
  let v8 : F := (-1 : ℤ) • a + (3 : ℤ) • e
  let v9 : F := (0 : ℤ) • a + (2 : ℤ) • e
  let v10 : F := (0 : ℤ) • a + (2 : ℤ) • e
  let v11 : F := (0 : ℤ) • a + (2 : ℤ) • e
  let v12 : F := (1 : ℤ) • a + (0 : ℤ) • e
  let v13 : F := (1 : ℤ) • a + (0 : ℤ) • e
  let v14 : F := (1 : ℤ) • a + (0 : ℤ) • e
  let v15 : F := (1 : ℤ) • a + (0 : ℤ) • e
  let v16 : F := (0 : ℤ) • a + (0 : ℤ) • e
  have vret : v16 = v0 := by simp only [v16,v0,zero_zsmul,zero_add] <;> rw [mod_three_smul e o3 (0)] <;> change (0 : ℤ) • e = 0 <;> simp
  have e0 : Edge (affine T a) (affine T (-a + (1 : ℤ) • e)) (L false v0) (R false v1) := by
    have eq : v1=v0 := rfl
    rw [eq]
    exact Edge.idEdge _ v0
  have e1 : Edge (affine T a) (affine T (-a + (1 : ℤ) • e)) (R false v1) (L false v2) := by
    have eq : T v2+a=v1 := by simp only [v2,v1,map_zero,map_add,map_zsmul,ha,he,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← eq]
    exact Edge.inv (Edge.marked0 v2)
  have e2 : Edge (affine T a) (affine T (-a + (1 : ℤ) • e)) (L false v2) (R false v3) := by
    have eq : v3=v2 := rfl
    rw [eq]
    exact Edge.idEdge _ v2
  have e3 : Edge (affine T a) (affine T (-a + (1 : ℤ) • e)) (R false v3) (L false v4) := by
    have eq : T v4+a=v3 := by simp only [v4,v3,map_zero,map_add,map_zsmul,ha,he,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← eq]
    exact Edge.inv (Edge.marked0 v4)
  have e4 : Edge (affine T a) (affine T (-a + (1 : ℤ) • e)) (L false v4) (R true v5) := by
    have eq : v5=v4 := rfl
    rw [eq]
    exact Edge.cross0 v4
  have e5 : Edge (affine T a) (affine T (-a + (1 : ℤ) • e)) (R true v5) (L true v6) := by
    have eq : T v6+(-a + (1 : ℤ) • e)=v5 := by simp only [v6,v5,map_zero,map_add,map_zsmul,ha,he,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← eq]
    exact Edge.inv (Edge.marked1 v6)
  have e6 : Edge (affine T a) (affine T (-a + (1 : ℤ) • e)) (L true v6) (R true v7) := by
    have eq : v7=v6 := rfl
    rw [eq]
    exact Edge.idEdge _ v6
  have e7 : Edge (affine T a) (affine T (-a + (1 : ℤ) • e)) (R true v7) (L false v8) := by
    have eq : v8=v7 := rfl
    rw [eq]
    exact Edge.inv (Edge.cross0 v7)
  have e8 : Edge (affine T a) (affine T (-a + (1 : ℤ) • e)) (L false v8) (R false v9) := by
    have eq : T v8+a=v9 := by simp only [v8,v9,map_zero,map_add,map_zsmul,ha,he,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← eq]
    exact Edge.marked0 v8
  have e9 : Edge (affine T a) (affine T (-a + (1 : ℤ) • e)) (R false v9) (L false v10) := by
    have eq : v10=v9 := rfl
    rw [eq]
    exact Edge.inv (Edge.idEdge _ v9)
  have e10 : Edge (affine T a) (affine T (-a + (1 : ℤ) • e)) (L false v10) (R true v11) := by
    have eq : v11=v10 := rfl
    rw [eq]
    exact Edge.cross0 v10
  have e11 : Edge (affine T a) (affine T (-a + (1 : ℤ) • e)) (R true v11) (L true v12) := by
    have eq : T v12+(-a + (1 : ℤ) • e)=v11 := by simp only [v12,v11,map_zero,map_add,map_zsmul,ha,he,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← eq]
    exact Edge.inv (Edge.marked1 v12)
  have e12 : Edge (affine T a) (affine T (-a + (1 : ℤ) • e)) (L true v12) (R true v13) := by
    have eq : v13=v12 := rfl
    rw [eq]
    exact Edge.idEdge _ v12
  have e13 : Edge (affine T a) (affine T (-a + (1 : ℤ) • e)) (R true v13) (L false v14) := by
    have eq : v14=v13 := rfl
    rw [eq]
    exact Edge.inv (Edge.cross0 v13)
  have e14 : Edge (affine T a) (affine T (-a + (1 : ℤ) • e)) (L false v14) (R false v15) := by
    have eq : v15=v14 := rfl
    rw [eq]
    exact Edge.idEdge _ v14
  have e15 : Edge (affine T a) (affine T (-a + (1 : ℤ) • e)) (R false v15) (L false v16) := by
    have eq : T v16+a=v15 := by simp only [v16,v15,map_zero,map_add,map_zsmul,ha,he,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← eq]
    exact Edge.inv (Edge.marked0 v16)
  have d0_2 : v0 ≠ v2 := by
    intro eq
    apply sep (1) (by decide) (by decide)
    calc
      _ = P v0-P v2 := by simp only [v0,v2,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d0_4 : v0 ≠ v4 := by
    intro eq
    apply sep (2) (by decide) (by decide)
    calc
      _ = P v0-P v4 := by simp only [v0,v4,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d0_8 : v0 ≠ v8 := by
    intro eq
    apply sep (1) (by decide) (by decide)
    calc
      _ = P v0-P v8 := by simp only [v0,v8,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d0_10 : v0 ≠ v10 := by
    intro eq
    apply nonzero_residue_smul o3 en (i:=(-2)) (by decide)
    calc
      _ = v0-v10 := by simp only [v0,v10,zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := sub_eq_zero.mpr eq
  have d0_14 : v0 ≠ v14 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v0-P v14 := by simp only [v0,v14,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d1_3 : v1 ≠ v3 := by
    intro eq
    apply sep (1) (by decide) (by decide)
    calc
      _ = P v1-P v3 := by simp only [v1,v3,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d1_9 : v1 ≠ v9 := by
    intro eq
    apply nonzero_residue_smul o3 en (i:=(-2)) (by decide)
    calc
      _ = v1-v9 := by simp only [v1,v9,zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := sub_eq_zero.mpr eq
  have d1_15 : v1 ≠ v15 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v1-P v15 := by simp only [v1,v15,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d2_4 : v2 ≠ v4 := by
    intro eq
    apply sep (1) (by decide) (by decide)
    calc
      _ = P v2-P v4 := by simp only [v2,v4,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d2_8 : v2 ≠ v8 := by
    intro eq
    apply nonzero_residue_smul o3 en (i:=(-2)) (by decide)
    calc
      _ = v2-v8 := by simp only [v2,v8,zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := sub_eq_zero.mpr eq
  have d2_10 : v2 ≠ v10 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v2-P v10 := by simp only [v2,v10,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d2_14 : v2 ≠ v14 := by
    intro eq
    apply sep (-2) (by decide) (by decide)
    calc
      _ = P v2-P v14 := by simp only [v2,v14,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d3_9 : v3 ≠ v9 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v3-P v9 := by simp only [v3,v9,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d3_15 : v3 ≠ v15 := by
    intro eq
    apply sep (-2) (by decide) (by decide)
    calc
      _ = P v3-P v15 := by simp only [v3,v15,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d4_8 : v4 ≠ v8 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v4-P v8 := by simp only [v4,v8,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d4_10 : v4 ≠ v10 := by
    intro eq
    apply sep (-2) (by decide) (by decide)
    calc
      _ = P v4-P v10 := by simp only [v4,v10,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d4_14 : v4 ≠ v14 := by
    intro eq
    apply sep (-3) (by decide) (by decide)
    calc
      _ = P v4-P v14 := by simp only [v4,v14,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d5_7 : v5 ≠ v7 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v5-P v7 := by simp only [v5,v7,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d5_11 : v5 ≠ v11 := by
    intro eq
    apply sep (-2) (by decide) (by decide)
    calc
      _ = P v5-P v11 := by simp only [v5,v11,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d5_13 : v5 ≠ v13 := by
    intro eq
    apply sep (-3) (by decide) (by decide)
    calc
      _ = P v5-P v13 := by simp only [v5,v13,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d6_12 : v6 ≠ v12 := by
    intro eq
    apply sep (-2) (by decide) (by decide)
    calc
      _ = P v6-P v12 := by simp only [v6,v12,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d7_11 : v7 ≠ v11 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v7-P v11 := by simp only [v7,v11,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d7_13 : v7 ≠ v13 := by
    intro eq
    apply sep (-2) (by decide) (by decide)
    calc
      _ = P v7-P v13 := by simp only [v7,v13,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d8_10 : v8 ≠ v10 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v8-P v10 := by simp only [v8,v10,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d8_14 : v8 ≠ v14 := by
    intro eq
    apply sep (-2) (by decide) (by decide)
    calc
      _ = P v8-P v14 := by simp only [v8,v14,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d9_15 : v9 ≠ v15 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v9-P v15 := by simp only [v9,v15,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d10_14 : v10 ≠ v14 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v10-P v14 := by simp only [v10,v14,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d11_13 : v11 ≠ v13 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v11-P v13 := by simp only [v11,v13,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  refine ⟨L false v0,[R false v1,L false v2,R false v3,L false v4,R true v5,L true v6,R true v7,L false v8,R false v9,L false v10,R true v11,L true v12,R true v13,L false v14,R false v15],rfl,?_,?_⟩
  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,d0_2,d0_4,d0_8,d0_10,d0_14,d1_3,d1_9,d1_15,d2_4,d2_8,d2_10,d2_14,d3_9,d3_15,d4_8,d4_10,d4_14,d5_7,d5_11,d5_13,d6_12,d7_11,d7_13,d8_10,d8_14,d9_15,d10_14,d11_13]
  · have ef : Edge (affine T a) (affine T (-a + (1 : ℤ) • e)) (R false v15) (L false v0) := by rw [← vret]; exact e15
    exact .step e0 (.step e1 (.step e2 (.step e3 (.step e4 (.step e5 (.step e6 (.step e7 (.step e8 (.step e9 (.step e10 (.step e11 (.step e12 (.step e13 (.step e14 (.edge ef)))))))))))))))
#print axioms opposite_three_tape_1

include ha he pe o3 en sep in
theorem opposite_three_tape_2 : HasCycle (affine T a) (affine T (-a + (2 : ℤ) • e)) 16 := by
  let v0 : F := (0 : ℤ) • a + (0 : ℤ) • e
  let v1 : F := (0 : ℤ) • a + (0 : ℤ) • e
  let v2 : F := (-1 : ℤ) • a + (1 : ℤ) • e
  let v3 : F := (-1 : ℤ) • a + (1 : ℤ) • e
  let v4 : F := (0 : ℤ) • a + (-1 : ℤ) • e
  let v5 : F := (0 : ℤ) • a + (-1 : ℤ) • e
  let v6 : F := (1 : ℤ) • a + (-4 : ℤ) • e
  let v7 : F := (1 : ℤ) • a + (-4 : ℤ) • e
  let v8 : F := (2 : ℤ) • a + (-8 : ℤ) • e
  let v9 : F := (2 : ℤ) • a + (-8 : ℤ) • e
  let v10 : F := (2 : ℤ) • a + (-8 : ℤ) • e
  let v11 : F := (2 : ℤ) • a + (-8 : ℤ) • e
  let v12 : F := (1 : ℤ) • a + (-9 : ℤ) • e
  let v13 : F := (1 : ℤ) • a + (-9 : ℤ) • e
  let v14 : F := (1 : ℤ) • a + (-9 : ℤ) • e
  let v15 : F := (0 : ℤ) • a + (-6 : ℤ) • e
  let v16 : F := (0 : ℤ) • a + (-6 : ℤ) • e
  have vret : v16 = v0 := by simp only [v16,v0,zero_zsmul,zero_add] <;> rw [mod_three_smul e o3 (-6)] <;> change (0 : ℤ) • e = 0 <;> simp
  have e0 : Edge (affine T a) (affine T (-a + (2 : ℤ) • e)) (L false v0) (R false v1) := by
    have eq : v1=v0 := rfl
    rw [eq]
    exact Edge.idEdge _ v0
  have e1 : Edge (affine T a) (affine T (-a + (2 : ℤ) • e)) (R false v1) (L false v2) := by
    have eq : T v2+a=v1 := by simp only [v2,v1,map_zero,map_add,map_zsmul,ha,he,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← eq]
    exact Edge.inv (Edge.marked0 v2)
  have e2 : Edge (affine T a) (affine T (-a + (2 : ℤ) • e)) (L false v2) (R true v3) := by
    have eq : v3=v2 := rfl
    rw [eq]
    exact Edge.cross0 v2
  have e3 : Edge (affine T a) (affine T (-a + (2 : ℤ) • e)) (R true v3) (L true v4) := by
    have eq : T v4+(-a + (2 : ℤ) • e)=v3 := by simp only [v4,v3,map_zero,map_add,map_zsmul,ha,he,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← eq]
    exact Edge.inv (Edge.marked1 v4)
  have e4 : Edge (affine T a) (affine T (-a + (2 : ℤ) • e)) (L true v4) (R true v5) := by
    have eq : v5=v4 := rfl
    rw [eq]
    exact Edge.idEdge _ v4
  have e5 : Edge (affine T a) (affine T (-a + (2 : ℤ) • e)) (R true v5) (L true v6) := by
    have eq : T v6+(-a + (2 : ℤ) • e)=v5 := by simp only [v6,v5,map_zero,map_add,map_zsmul,ha,he,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← eq]
    exact Edge.inv (Edge.marked1 v6)
  have e6 : Edge (affine T a) (affine T (-a + (2 : ℤ) • e)) (L true v6) (R true v7) := by
    have eq : v7=v6 := rfl
    rw [eq]
    exact Edge.idEdge _ v6
  have e7 : Edge (affine T a) (affine T (-a + (2 : ℤ) • e)) (R true v7) (L true v8) := by
    have eq : T v8+(-a + (2 : ℤ) • e)=v7 := by simp only [v8,v7,map_zero,map_add,map_zsmul,ha,he,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← eq]
    exact Edge.inv (Edge.marked1 v8)
  have e8 : Edge (affine T a) (affine T (-a + (2 : ℤ) • e)) (L true v8) (R true v9) := by
    have eq : v9=v8 := rfl
    rw [eq]
    exact Edge.idEdge _ v8
  have e9 : Edge (affine T a) (affine T (-a + (2 : ℤ) • e)) (R true v9) (L false v10) := by
    have eq : v10=v9 := rfl
    rw [eq]
    exact Edge.inv (Edge.cross0 v9)
  have e10 : Edge (affine T a) (affine T (-a + (2 : ℤ) • e)) (L false v10) (R false v11) := by
    have eq : v11=v10 := rfl
    rw [eq]
    exact Edge.idEdge _ v10
  have e11 : Edge (affine T a) (affine T (-a + (2 : ℤ) • e)) (R false v11) (L false v12) := by
    have eq : T v12+a=v11 := by simp only [v12,v11,map_zero,map_add,map_zsmul,ha,he,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← eq]
    exact Edge.inv (Edge.marked0 v12)
  have e12 : Edge (affine T a) (affine T (-a + (2 : ℤ) • e)) (L false v12) (R true v13) := by
    have eq : v13=v12 := rfl
    rw [eq]
    exact Edge.cross0 v12
  have e13 : Edge (affine T a) (affine T (-a + (2 : ℤ) • e)) (R true v13) (L true v14) := by
    have eq : v14=v13 := rfl
    rw [eq]
    exact Edge.inv (Edge.idEdge _ v13)
  have e14 : Edge (affine T a) (affine T (-a + (2 : ℤ) • e)) (L true v14) (R true v15) := by
    have eq : T v14+(-a + (2 : ℤ) • e)=v15 := by simp only [v14,v15,map_zero,map_add,map_zsmul,ha,he,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← eq]
    exact Edge.marked1 v14
  have e15 : Edge (affine T a) (affine T (-a + (2 : ℤ) • e)) (R true v15) (L false v16) := by
    have eq : v16=v15 := rfl
    rw [eq]
    exact Edge.inv (Edge.cross0 v15)
  have d0_2 : v0 ≠ v2 := by
    intro eq
    apply sep (1) (by decide) (by decide)
    calc
      _ = P v0-P v2 := by simp only [v0,v2,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d0_10 : v0 ≠ v10 := by
    intro eq
    apply sep (-2) (by decide) (by decide)
    calc
      _ = P v0-P v10 := by simp only [v0,v10,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d0_12 : v0 ≠ v12 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v0-P v12 := by simp only [v0,v12,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d1_11 : v1 ≠ v11 := by
    intro eq
    apply sep (-2) (by decide) (by decide)
    calc
      _ = P v1-P v11 := by simp only [v1,v11,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d2_10 : v2 ≠ v10 := by
    intro eq
    apply sep (-3) (by decide) (by decide)
    calc
      _ = P v2-P v10 := by simp only [v2,v10,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d2_12 : v2 ≠ v12 := by
    intro eq
    apply sep (-2) (by decide) (by decide)
    calc
      _ = P v2-P v12 := by simp only [v2,v12,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d3_5 : v3 ≠ v5 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v3-P v5 := by simp only [v3,v5,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d3_7 : v3 ≠ v7 := by
    intro eq
    apply sep (-2) (by decide) (by decide)
    calc
      _ = P v3-P v7 := by simp only [v3,v7,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d3_9 : v3 ≠ v9 := by
    intro eq
    apply sep (-3) (by decide) (by decide)
    calc
      _ = P v3-P v9 := by simp only [v3,v9,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d3_13 : v3 ≠ v13 := by
    intro eq
    apply sep (-2) (by decide) (by decide)
    calc
      _ = P v3-P v13 := by simp only [v3,v13,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d3_15 : v3 ≠ v15 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v3-P v15 := by simp only [v3,v15,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d4_6 : v4 ≠ v6 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v4-P v6 := by simp only [v4,v6,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d4_8 : v4 ≠ v8 := by
    intro eq
    apply sep (-2) (by decide) (by decide)
    calc
      _ = P v4-P v8 := by simp only [v4,v8,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d4_14 : v4 ≠ v14 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v4-P v14 := by simp only [v4,v14,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d5_7 : v5 ≠ v7 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v5-P v7 := by simp only [v5,v7,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d5_9 : v5 ≠ v9 := by
    intro eq
    apply sep (-2) (by decide) (by decide)
    calc
      _ = P v5-P v9 := by simp only [v5,v9,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d5_13 : v5 ≠ v13 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v5-P v13 := by simp only [v5,v13,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d5_15 : v5 ≠ v15 := by
    intro eq
    apply nonzero_residue_smul o3 en (i:=(5)) (by decide)
    calc
      _ = v5-v15 := by simp only [v5,v15,zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := sub_eq_zero.mpr eq
  have d6_8 : v6 ≠ v8 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v6-P v8 := by simp only [v6,v8,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d6_14 : v6 ≠ v14 := by
    intro eq
    apply nonzero_residue_smul o3 en (i:=(5)) (by decide)
    calc
      _ = v6-v14 := by simp only [v6,v14,zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := sub_eq_zero.mpr eq
  have d7_9 : v7 ≠ v9 := by
    intro eq
    apply sep (-1) (by decide) (by decide)
    calc
      _ = P v7-P v9 := by simp only [v7,v9,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d7_13 : v7 ≠ v13 := by
    intro eq
    apply nonzero_residue_smul o3 en (i:=(5)) (by decide)
    calc
      _ = v7-v13 := by simp only [v7,v13,zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := sub_eq_zero.mpr eq
  have d7_15 : v7 ≠ v15 := by
    intro eq
    apply sep (1) (by decide) (by decide)
    calc
      _ = P v7-P v15 := by simp only [v7,v15,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d8_14 : v8 ≠ v14 := by
    intro eq
    apply sep (1) (by decide) (by decide)
    calc
      _ = P v8-P v14 := by simp only [v8,v14,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d9_13 : v9 ≠ v13 := by
    intro eq
    apply sep (1) (by decide) (by decide)
    calc
      _ = P v9-P v13 := by simp only [v9,v13,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d9_15 : v9 ≠ v15 := by
    intro eq
    apply sep (2) (by decide) (by decide)
    calc
      _ = P v9-P v15 := by simp only [v9,v15,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d10_12 : v10 ≠ v12 := by
    intro eq
    apply sep (1) (by decide) (by decide)
    calc
      _ = P v10-P v12 := by simp only [v10,v12,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  have d13_15 : v13 ≠ v15 := by
    intro eq
    apply sep (1) (by decide) (by decide)
    calc
      _ = P v13-P v15 := by simp only [v13,v15,map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel
      _ = 0 := sub_eq_zero.mpr (congrArg P eq)
  refine ⟨L false v0,[R false v1,L false v2,R true v3,L true v4,R true v5,L true v6,R true v7,L true v8,R true v9,L false v10,R false v11,L false v12,R true v13,L true v14,R true v15],rfl,?_,?_⟩
  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,d0_2,d0_10,d0_12,d1_11,d2_10,d2_12,d3_5,d3_7,d3_9,d3_13,d3_15,d4_6,d4_8,d4_14,d5_7,d5_9,d5_13,d5_15,d6_8,d6_14,d7_9,d7_13,d7_15,d8_14,d9_13,d9_15,d10_12,d13_15]
  · have ef : Edge (affine T a) (affine T (-a + (2 : ℤ) • e)) (R true v15) (L false v0) := by rw [← vret]; exact e15
    exact .step e0 (.step e1 (.step e2 (.step e3 (.step e4 (.step e5 (.step e6 (.step e7 (.step e8 (.step e9 (.step e10 (.step e11 (.step e12 (.step e13 (.step e14 (.edge ef)))))))))))))))
#print axioms opposite_three_tape_2

end OrderTwoSlit
