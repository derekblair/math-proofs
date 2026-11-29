import LaurentSupport
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace OrderTwoSlit.General
open OrderTwoRecover
variable {F : Type*} [AddCommGroup F] (T : F ≃+ F) (a b : F)

def laurentRows : List (Nat × F) := [
  (3,(-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)) + (-1 : ℤ) • (T (T (b)))),
  (2,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))),
  (1,(1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (-1 : ℤ) • (T.symm (T.symm (b)))),
  (2,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)),
  (3,(-1 : ℤ) • (T (T (a))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))),
  (1,(-1 : ℤ) • (a)),
  (1,(1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (b)),
  (2,(-1 : ℤ) • (T (a)) + (-1 : ℤ) • (b)),
  (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b)),
  (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))),
  (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)),
  (1,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)),
  (3,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)) + (-1 : ℤ) • (T (T (b)))),
  (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))),
  (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)),
  (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b))))),
  (1,(1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)),
  (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (T.symm (b)))),
  (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b)),
  (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)),
  (3,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (T (T (a))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))),
  (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b))),
  (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b))),
  (1,(1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b)))]

set_option maxHeartbeats 0 in
theorem w32_of_laurent_avoid (x : F) (anti : antiFree T)
    (pa : ∀ y, difference T y ≠ a) (pb : ∀ y, difference T y ≠ b)
    (hmove : T (b-a) ≠ b-a) (hplus : T (T (b-a)) ≠ -(b-a))
    (avoid : ∀ row ∈ laurentRows T a b, gapExpr T row.1 x ≠ row.2) :
    HasCycle (affine T a) (affine T b) 32 := by
  have hnotzero : b-a ≠ 0 := by
    intro e
    apply hmove
    rw [e,map_zero]
  have hminus := square_nonfixed T anti hmove

  let v0 : F := x + (0)
  let v1 : F := x + (0)
  let v2 : F := x + (0)
  let v3 : F := T (x) + ((1 : ℤ) • (b))
  let v4 : F := T (x) + ((1 : ℤ) • (b))
  let v5 : F := T (T (x)) + ((1 : ℤ) • (b) + (1 : ℤ) • (T (b)))
  let v6 : F := T (T (x)) + ((1 : ℤ) • (b) + (1 : ℤ) • (T (b)))
  let v7 : F := T (T (T (x))) + ((1 : ℤ) • (b) + (1 : ℤ) • (T (b)) + (1 : ℤ) • (T (T (b))))
  let v8 : F := T (T (T (x))) + ((1 : ℤ) • (b) + (1 : ℤ) • (T (b)) + (1 : ℤ) • (T (T (b))))
  let v9 : F := T (T (T (x))) + ((1 : ℤ) • (b) + (1 : ℤ) • (T (b)) + (1 : ℤ) • (T (T (b))))
  let v10 : F := T (T (x)) + ((-1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (b)) + (1 : ℤ) • (b) + (1 : ℤ) • (T (b)))
  let v11 : F := T (T (x)) + ((-1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (b)) + (1 : ℤ) • (b) + (1 : ℤ) • (T (b)))
  let v12 : F := T (x) + ((-1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (T.symm (b))) + (1 : ℤ) • (b))
  let v13 : F := T (x) + ((-1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (T.symm (b))) + (1 : ℤ) • (b))
  let v14 : F := x + ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))))
  let v15 : F := x + ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))))
  let v16 : F := x + ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))))
  let v17 : F := T (x) + ((-1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (b))))
  let v18 : F := T (x) + ((-1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (b))))
  let v19 : F := T (x) + ((-1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (b))))
  let v20 : F := T (x) + ((-1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (b))))
  let v21 : F := T (T (x)) + ((-1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (b)) + (1 : ℤ) • (b))
  let v22 : F := T (T (x)) + ((-1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (b)) + (1 : ℤ) • (b))
  let v23 : F := T (T (T (x))) + ((1 : ℤ) • (T (T (a))) + (1 : ℤ) • (b) + (1 : ℤ) • (T (b)))
  let v24 : F := T (T (T (x))) + ((1 : ℤ) • (T (T (a))) + (1 : ℤ) • (b) + (1 : ℤ) • (T (b)))
  let v25 : F := T (T (T (x))) + ((1 : ℤ) • (T (T (a))) + (1 : ℤ) • (b) + (1 : ℤ) • (T (b)))
  let v26 : F := T (T (x)) + ((1 : ℤ) • (T (a)) + (1 : ℤ) • (b))
  let v27 : F := T (T (x)) + ((1 : ℤ) • (T (a)) + (1 : ℤ) • (b))
  let v28 : F := T (x) + ((1 : ℤ) • (a))
  let v29 : F := T (x) + ((1 : ℤ) • (a))
  let v30 : F := T (x) + ((1 : ℤ) • (a))
  let v31 : F := T (x) + ((1 : ℤ) • (a))
  let v32 : F := x + (0)
  have e0 : Edge (affine T a) (affine T b) (L false v0) (R true v1) := by
    have h : v1 = v0 := rfl
    rw [h]
    exact Edge.cross0 v0
  have e1 : Edge (affine T a) (affine T b) (R true v1) (L true v2) := by
    have h : v2 = v1 := rfl
    rw [h]
    exact Edge.inv (Edge.idEdge _ v1)
  have e2 : Edge (affine T a) (affine T b) (L true v2) (R true v3) := by
    have h : T v2+b=v3 := by simp only [v2,v3,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← h]
    exact Edge.marked1 v2
  have e3 : Edge (affine T a) (affine T b) (R true v3) (L true v4) := by
    have h : v4 = v3 := rfl
    rw [h]
    exact Edge.inv (Edge.idEdge _ v3)
  have e4 : Edge (affine T a) (affine T b) (L true v4) (R true v5) := by
    have h : T v4+b=v5 := by simp only [v4,v5,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← h]
    exact Edge.marked1 v4
  have e5 : Edge (affine T a) (affine T b) (R true v5) (L true v6) := by
    have h : v6 = v5 := rfl
    rw [h]
    exact Edge.inv (Edge.idEdge _ v5)
  have e6 : Edge (affine T a) (affine T b) (L true v6) (R true v7) := by
    have h : T v6+b=v7 := by simp only [v6,v7,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← h]
    exact Edge.marked1 v6
  have e7 : Edge (affine T a) (affine T b) (R true v7) (L false v8) := by
    have h : v8 = v7 := rfl
    rw [h]
    exact Edge.inv (Edge.cross0 v7)
  have e8 : Edge (affine T a) (affine T b) (L false v8) (R false v9) := by
    have h : v9 = v8 := rfl
    rw [h]
    exact Edge.idEdge _ v8
  have e9 : Edge (affine T a) (affine T b) (R false v9) (L false v10) := by
    have h : T v10+a=v9 := by simp only [v10,v9,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← h]
    exact Edge.inv (Edge.marked0 v10)
  have e10 : Edge (affine T a) (affine T b) (L false v10) (R true v11) := by
    have h : v11 = v10 := rfl
    rw [h]
    exact Edge.cross0 v10
  have e11 : Edge (affine T a) (affine T b) (R true v11) (L true v12) := by
    have h : T v12+b=v11 := by simp only [v12,v11,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← h]
    exact Edge.inv (Edge.marked1 v12)
  have e12 : Edge (affine T a) (affine T b) (L true v12) (R true v13) := by
    have h : v13 = v12 := rfl
    rw [h]
    exact Edge.idEdge _ v12
  have e13 : Edge (affine T a) (affine T b) (R true v13) (L true v14) := by
    have h : T v14+b=v13 := by simp only [v14,v13,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← h]
    exact Edge.inv (Edge.marked1 v14)
  have e14 : Edge (affine T a) (affine T b) (L true v14) (R true v15) := by
    have h : v15 = v14 := rfl
    rw [h]
    exact Edge.idEdge _ v14
  have e15 : Edge (affine T a) (affine T b) (R true v15) (L false v16) := by
    have h : v16 = v15 := rfl
    rw [h]
    exact Edge.inv (Edge.cross0 v15)
  have e16 : Edge (affine T a) (affine T b) (L false v16) (R false v17) := by
    have h : T v16+a=v17 := by simp only [v16,v17,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← h]
    exact Edge.marked0 v16
  have e17 : Edge (affine T a) (affine T b) (R false v17) (L false v18) := by
    have h : v18 = v17 := rfl
    rw [h]
    exact Edge.inv (Edge.idEdge _ v17)
  have e18 : Edge (affine T a) (affine T b) (L false v18) (R true v19) := by
    have h : v19 = v18 := rfl
    rw [h]
    exact Edge.cross0 v18
  have e19 : Edge (affine T a) (affine T b) (R true v19) (L true v20) := by
    have h : v20 = v19 := rfl
    rw [h]
    exact Edge.inv (Edge.idEdge _ v19)
  have e20 : Edge (affine T a) (affine T b) (L true v20) (R true v21) := by
    have h : T v20+b=v21 := by simp only [v20,v21,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← h]
    exact Edge.marked1 v20
  have e21 : Edge (affine T a) (affine T b) (R true v21) (L false v22) := by
    have h : v22 = v21 := rfl
    rw [h]
    exact Edge.inv (Edge.cross0 v21)
  have e22 : Edge (affine T a) (affine T b) (L false v22) (R false v23) := by
    have h : T v22+a=v23 := by simp only [v22,v23,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← h]
    exact Edge.marked0 v22
  have e23 : Edge (affine T a) (affine T b) (R false v23) (L false v24) := by
    have h : v24 = v23 := rfl
    rw [h]
    exact Edge.inv (Edge.idEdge _ v23)
  have e24 : Edge (affine T a) (affine T b) (L false v24) (R true v25) := by
    have h : v25 = v24 := rfl
    rw [h]
    exact Edge.cross0 v24
  have e25 : Edge (affine T a) (affine T b) (R true v25) (L true v26) := by
    have h : T v26+b=v25 := by simp only [v26,v25,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← h]
    exact Edge.inv (Edge.marked1 v26)
  have e26 : Edge (affine T a) (affine T b) (L true v26) (R true v27) := by
    have h : v27 = v26 := rfl
    rw [h]
    exact Edge.idEdge _ v26
  have e27 : Edge (affine T a) (affine T b) (R true v27) (L true v28) := by
    have h : T v28+b=v27 := by simp only [v28,v27,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← h]
    exact Edge.inv (Edge.marked1 v28)
  have e28 : Edge (affine T a) (affine T b) (L true v28) (R true v29) := by
    have h : v29 = v28 := rfl
    rw [h]
    exact Edge.idEdge _ v28
  have e29 : Edge (affine T a) (affine T b) (R true v29) (L false v30) := by
    have h : v30 = v29 := rfl
    rw [h]
    exact Edge.inv (Edge.cross0 v29)
  have e30 : Edge (affine T a) (affine T b) (L false v30) (R false v31) := by
    have h : v31 = v30 := rfl
    rw [h]
    exact Edge.idEdge _ v30
  have e31 : Edge (affine T a) (affine T b) (R false v31) (L false v32) := by
    have h : T v32+a=v31 := by simp only [v32,v31,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
    rw [← h]
    exact Edge.inv (Edge.marked0 v32)
  have h0_16 : v0 ≠ v16 := by
    intro he
    have h0 : T.symm (T.symm (T.symm (b-a))) = 0 := by
      calc
        _ = v16-v0 := by simp only [v0,v16,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact hnotzero (T.symm.injective (by simpa only [map_zero] using T.symm.injective (by simpa only [map_zero] using T.symm.injective (by simpa only [map_zero] using h0))))
  have h1_15 : v1 ≠ v15 := by
    intro he
    have h0 : T.symm (T.symm (T.symm (b-a))) = 0 := by
      calc
        _ = v15-v1 := by simp only [v1,v15,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact hnotzero (T.symm.injective (by simpa only [map_zero] using T.symm.injective (by simpa only [map_zero] using T.symm.injective (by simpa only [map_zero] using h0))))
  have h2_14 : v2 ≠ v14 := by
    intro he
    have h0 : T.symm (T.symm (T.symm (b-a))) = 0 := by
      calc
        _ = v14-v2 := by simp only [v2,v14,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact hnotzero (T.symm.injective (by simpa only [map_zero] using T.symm.injective (by simpa only [map_zero] using T.symm.injective (by simpa only [map_zero] using h0))))
  have h3_13 : v3 ≠ v13 := by
    intro he
    have h0 : T.symm (T.symm (b-a)) = 0 := by
      calc
        _ = v13-v3 := by simp only [v3,v13,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact hnotzero (T.symm.injective (by simpa only [map_zero] using T.symm.injective (by simpa only [map_zero] using h0)))
  have h3_19 : v3 ≠ v19 := by
    intro he
    have h0 : T.symm (T.symm ((b-a)-T (T (b-a)))) = 0 := by
      calc
        _ = v19-v3 := by simp only [v3,v19,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (sub_ne_zero.mpr (Ne.symm hminus)) (T.symm.injective (by simpa only [map_zero] using T.symm.injective (by simpa only [map_zero] using h0)))
  have h3_29 : v3 ≠ v29 := by
    intro he
    have h0 : b-a = 0 := by
      calc
        _ = v3-v29 := by simp only [v3,v29,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he
    exact hnotzero (h0)
  have h4_12 : v4 ≠ v12 := by
    intro he
    have h0 : T.symm (T.symm (b-a)) = 0 := by
      calc
        _ = v12-v4 := by simp only [v4,v12,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact hnotzero (T.symm.injective (by simpa only [map_zero] using T.symm.injective (by simpa only [map_zero] using h0)))
  have h4_20 : v4 ≠ v20 := by
    intro he
    have h0 : T.symm (T.symm ((b-a)-T (T (b-a)))) = 0 := by
      calc
        _ = v20-v4 := by simp only [v4,v20,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (sub_ne_zero.mpr (Ne.symm hminus)) (T.symm.injective (by simpa only [map_zero] using T.symm.injective (by simpa only [map_zero] using h0)))
  have h4_28 : v4 ≠ v28 := by
    intro he
    have h0 : b-a = 0 := by
      calc
        _ = v4-v28 := by simp only [v4,v28,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he
    exact hnotzero (h0)
  have h5_11 : v5 ≠ v11 := by
    intro he
    have h0 : T.symm (b-a) = 0 := by
      calc
        _ = v11-v5 := by simp only [v5,v11,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact hnotzero (T.symm.injective (by simpa only [map_zero] using h0))
  have h5_21 : v5 ≠ v21 := by
    intro he
    have h0 : T.symm ((b-a)-T (T (b-a))) = 0 := by
      calc
        _ = v21-v5 := by simp only [v5,v21,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (sub_ne_zero.mpr (Ne.symm hminus)) (T.symm.injective (by simpa only [map_zero] using h0))
  have h5_27 : v5 ≠ v27 := by
    intro he
    have h0 : T (b-a) = 0 := by
      calc
        _ = v5-v27 := by simp only [v5,v27,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he
    exact hnotzero (T.injective (by simpa only [map_zero] using h0))
  have h6_26 : v6 ≠ v26 := by
    intro he
    have h0 : T (b-a) = 0 := by
      calc
        _ = v6-v26 := by simp only [v6,v26,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he
    exact hnotzero (T.injective (by simpa only [map_zero] using h0))
  have h7_25 : v7 ≠ v25 := by
    intro he
    have h0 : T (T (b-a)) = 0 := by
      calc
        _ = v7-v25 := by simp only [v7,v25,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he
    exact hnotzero (T.injective (by simpa only [map_zero] using T.injective (by simpa only [map_zero] using h0)))
  have h8_24 : v8 ≠ v24 := by
    intro he
    have h0 : T (T (b-a)) = 0 := by
      calc
        _ = v8-v24 := by simp only [v8,v24,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he
    exact hnotzero (T.injective (by simpa only [map_zero] using T.injective (by simpa only [map_zero] using h0)))
  have h9_23 : v9 ≠ v23 := by
    intro he
    have h0 : T (T (b-a)) = 0 := by
      calc
        _ = v9-v23 := by simp only [v9,v23,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he
    exact hnotzero (T.injective (by simpa only [map_zero] using T.injective (by simpa only [map_zero] using h0)))
  have h10_22 : v10 ≠ v22 := by
    intro he
    have h0 : T (b-a) = 0 := by
      calc
        _ = v10-v22 := by simp only [v10,v22,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he
    exact hnotzero (T.injective (by simpa only [map_zero] using h0))
  have h11_21 : v11 ≠ v21 := by
    intro he
    have h0 : T (b-a) = 0 := by
      calc
        _ = v11-v21 := by simp only [v11,v21,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he
    exact hnotzero (T.injective (by simpa only [map_zero] using h0))
  have h11_27 : v11 ≠ v27 := by
    intro he
    have h0 : T.symm (T (T (b-a))+(b-a)) = 0 := by
      calc
        _ = v11-v27 := by simp only [v11,v27,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he
    exact (fun h => hplus (eq_neg_of_add_eq_zero_left h)) (T.symm.injective (by simpa only [map_zero] using h0))
  have h12_20 : v12 ≠ v20 := by
    intro he
    have h0 : b-a = 0 := by
      calc
        _ = v12-v20 := by simp only [v12,v20,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he
    exact hnotzero (h0)
  have h12_28 : v12 ≠ v28 := by
    intro he
    have h0 : T.symm (T.symm (T (T (b-a))+(b-a))) = 0 := by
      calc
        _ = v12-v28 := by simp only [v12,v28,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he
    exact (fun h => hplus (eq_neg_of_add_eq_zero_left h)) (T.symm.injective (by simpa only [map_zero] using T.symm.injective (by simpa only [map_zero] using h0)))
  have h13_19 : v13 ≠ v19 := by
    intro he
    have h0 : b-a = 0 := by
      calc
        _ = v13-v19 := by simp only [v13,v19,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he
    exact hnotzero (h0)
  have h13_29 : v13 ≠ v29 := by
    intro he
    have h0 : T.symm (T.symm (T (T (b-a))+(b-a))) = 0 := by
      calc
        _ = v13-v29 := by simp only [v13,v29,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he
    exact (fun h => hplus (eq_neg_of_add_eq_zero_left h)) (T.symm.injective (by simpa only [map_zero] using T.symm.injective (by simpa only [map_zero] using h0)))
  have h17_31 : v17 ≠ v31 := by
    intro he
    have h0 : T.symm (T.symm (b-a)) = 0 := by
      calc
        _ = v17-v31 := by simp only [v17,v31,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he
    exact hnotzero (T.symm.injective (by simpa only [map_zero] using T.symm.injective (by simpa only [map_zero] using h0)))
  have h18_30 : v18 ≠ v30 := by
    intro he
    have h0 : T.symm (T.symm (b-a)) = 0 := by
      calc
        _ = v18-v30 := by simp only [v18,v30,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he
    exact hnotzero (T.symm.injective (by simpa only [map_zero] using T.symm.injective (by simpa only [map_zero] using h0)))
  have h19_29 : v19 ≠ v29 := by
    intro he
    have h0 : T.symm (T.symm (b-a)) = 0 := by
      calc
        _ = v19-v29 := by simp only [v19,v29,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he
    exact hnotzero (T.symm.injective (by simpa only [map_zero] using T.symm.injective (by simpa only [map_zero] using h0)))
  have h20_28 : v20 ≠ v28 := by
    intro he
    have h0 : T.symm (T.symm (b-a)) = 0 := by
      calc
        _ = v20-v28 := by simp only [v20,v28,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he
    exact hnotzero (T.symm.injective (by simpa only [map_zero] using T.symm.injective (by simpa only [map_zero] using h0)))
  have h21_27 : v21 ≠ v27 := by
    intro he
    have h0 : T.symm (b-a) = 0 := by
      calc
        _ = v21-v27 := by simp only [v21,v27,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
        _ = 0 := sub_eq_zero.mpr he
    exact hnotzero (T.symm.injective (by simpa only [map_zero] using h0))
  have h1_3 : v1 ≠ v3 := by
    intro he
    apply affine_neq_fixed T b pb v1
    calc
      (affine T b).run v1 = v3 := by simp only [affine,v1,v3,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
      _ = _ := he.symm
  have h1_5 : v1 ≠ v5 := by
    intro he
    apply affine_square_neq_fixed T anti b pb v1
    calc
      (affine T b).run ((affine T b).run v1) = v5 := by simp only [affine,v1,v5,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
      _ = _ := he.symm
  have h2_4 : v2 ≠ v4 := by
    intro he
    apply affine_neq_fixed T b pb v2
    calc
      (affine T b).run v2 = v4 := by simp only [affine,v2,v4,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
      _ = _ := he.symm
  have h2_6 : v2 ≠ v6 := by
    intro he
    apply affine_square_neq_fixed T anti b pb v2
    calc
      (affine T b).run ((affine T b).run v2) = v6 := by simp only [affine,v2,v6,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
      _ = _ := he.symm
  have h3_5 : v3 ≠ v5 := by
    intro he
    apply affine_neq_fixed T b pb v3
    calc
      (affine T b).run v3 = v5 := by simp only [affine,v3,v5,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
      _ = _ := he.symm
  have h3_7 : v3 ≠ v7 := by
    intro he
    apply affine_square_neq_fixed T anti b pb v3
    calc
      (affine T b).run ((affine T b).run v3) = v7 := by simp only [affine,v3,v7,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
      _ = _ := he.symm
  have h4_6 : v4 ≠ v6 := by
    intro he
    apply affine_neq_fixed T b pb v4
    calc
      (affine T b).run v4 = v6 := by simp only [affine,v4,v6,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
      _ = _ := he.symm
  have h5_7 : v5 ≠ v7 := by
    intro he
    apply affine_neq_fixed T b pb v5
    calc
      (affine T b).run v5 = v7 := by simp only [affine,v5,v7,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
      _ = _ := he.symm
  have h8_10 : v8 ≠ v10 := by
    intro he
    apply affine_neq_fixed T a pa v10
    calc
      (affine T a).run v10 = v8 := by simp only [affine,v8,v10,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
      _ = _ := he
  have h11_13 : v11 ≠ v13 := by
    intro he
    apply affine_neq_fixed T b pb v13
    calc
      (affine T b).run v13 = v11 := by simp only [affine,v11,v13,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
      _ = _ := he
  have h11_15 : v11 ≠ v15 := by
    intro he
    apply affine_square_neq_fixed T anti b pb v15
    calc
      (affine T b).run ((affine T b).run v15) = v11 := by simp only [affine,v11,v15,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
      _ = _ := he
  have h12_14 : v12 ≠ v14 := by
    intro he
    apply affine_neq_fixed T b pb v14
    calc
      (affine T b).run v14 = v12 := by simp only [affine,v12,v14,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
      _ = _ := he
  have h13_15 : v13 ≠ v15 := by
    intro he
    apply affine_neq_fixed T b pb v15
    calc
      (affine T b).run v15 = v13 := by simp only [affine,v13,v15,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
      _ = _ := he
  have h16_18 : v16 ≠ v18 := by
    intro he
    apply affine_neq_fixed T a pa v16
    calc
      (affine T a).run v16 = v18 := by simp only [affine,v16,v18,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
      _ = _ := he.symm
  have h19_21 : v19 ≠ v21 := by
    intro he
    apply affine_neq_fixed T b pb v19
    calc
      (affine T b).run v19 = v21 := by simp only [affine,v19,v21,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
      _ = _ := he.symm
  have h22_24 : v22 ≠ v24 := by
    intro he
    apply affine_neq_fixed T a pa v22
    calc
      (affine T a).run v22 = v24 := by simp only [affine,v22,v24,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
      _ = _ := he.symm
  have h25_27 : v25 ≠ v27 := by
    intro he
    apply affine_neq_fixed T b pb v27
    calc
      (affine T b).run v27 = v25 := by simp only [affine,v25,v27,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
      _ = _ := he
  have h25_29 : v25 ≠ v29 := by
    intro he
    apply affine_square_neq_fixed T anti b pb v29
    calc
      (affine T b).run ((affine T b).run v29) = v25 := by simp only [affine,v25,v29,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
      _ = _ := he
  have h26_28 : v26 ≠ v28 := by
    intro he
    apply affine_neq_fixed T b pb v28
    calc
      (affine T b).run v28 = v26 := by simp only [affine,v26,v28,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
      _ = _ := he
  have h27_29 : v27 ≠ v29 := by
    intro he
    apply affine_neq_fixed T b pb v29
    calc
      (affine T b).run v29 = v27 := by simp only [affine,v27,v29,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] <;> abel
      _ = _ := he
  have h0_8 : v0 ≠ v8 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v0,v8,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)) + (-1 : ℤ) • (T (T (b))))-gapExpr T 3 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (3,(-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)) + (-1 : ℤ) • (T (T (b)))) (show (3,(-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)) + (-1 : ℤ) • (T (T (b)))) ∈ laurentRows T a b from List.mem_cons_self) (sub_eq_zero.mp hh).symm
  have h0_10 : v0 ≠ v10 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v0,v10,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) (show (2,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_self)) (sub_eq_zero.mp hh).symm
  have h0_18 : v0 ≠ v18 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v0,v18,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (-1 : ℤ) • (T.symm (T.symm (b))))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (-1 : ℤ) • (T.symm (T.symm (b)))) (show (1,(1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (-1 : ℤ) • (T.symm (T.symm (b)))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))) (sub_eq_zero.mp hh).symm
  have h0_22 : v0 ≠ v22 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v0,v22,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) (show (2,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))) (sub_eq_zero.mp hh).symm
  have h0_24 : v0 ≠ v24 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v0,v24,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T (T (a))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)))-gapExpr T 3 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (3,(-1 : ℤ) • (T (T (a))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) (show (3,(-1 : ℤ) • (T (T (a))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))) (sub_eq_zero.mp hh).symm
  have h0_30 : v0 ≠ v30 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v0,v30,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (a))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (a)) (show (1,(-1 : ℤ) • (a)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))) (sub_eq_zero.mp hh).symm
  have h1_7 : v1 ≠ v7 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v1,v7,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)) + (-1 : ℤ) • (T (T (b))))-gapExpr T 3 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (3,(-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)) + (-1 : ℤ) • (T (T (b)))) (show (3,(-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)) + (-1 : ℤ) • (T (T (b)))) ∈ laurentRows T a b from List.mem_cons_self) (sub_eq_zero.mp hh).symm
  have h1_11 : v1 ≠ v11 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v1,v11,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) (show (2,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_self)) (sub_eq_zero.mp hh).symm
  have h1_13 : v1 ≠ v13 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v1,v13,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (b))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (b)) (show (1,(1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))) (sub_eq_zero.mp hh).symm
  have h1_19 : v1 ≠ v19 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v1,v19,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (-1 : ℤ) • (T.symm (T.symm (b))))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (-1 : ℤ) • (T.symm (T.symm (b)))) (show (1,(1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (-1 : ℤ) • (T.symm (T.symm (b)))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))) (sub_eq_zero.mp hh).symm
  have h1_21 : v1 ≠ v21 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v1,v21,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) (show (2,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))) (sub_eq_zero.mp hh).symm
  have h1_25 : v1 ≠ v25 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v1,v25,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T (T (a))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)))-gapExpr T 3 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (3,(-1 : ℤ) • (T (T (a))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) (show (3,(-1 : ℤ) • (T (T (a))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))) (sub_eq_zero.mp hh).symm
  have h1_27 : v1 ≠ v27 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v1,v27,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T (a)) + (-1 : ℤ) • (b))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(-1 : ℤ) • (T (a)) + (-1 : ℤ) • (b)) (show (2,(-1 : ℤ) • (T (a)) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))) (sub_eq_zero.mp hh).symm
  have h1_29 : v1 ≠ v29 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v1,v29,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (a))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (a)) (show (1,(-1 : ℤ) • (a)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))) (sub_eq_zero.mp hh).symm
  have h2_12 : v2 ≠ v12 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v2,v12,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (b))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (b)) (show (1,(1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))) (sub_eq_zero.mp hh).symm
  have h2_20 : v2 ≠ v20 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v2,v20,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (-1 : ℤ) • (T.symm (T.symm (b))))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (-1 : ℤ) • (T.symm (T.symm (b)))) (show (1,(1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (-1 : ℤ) • (T.symm (T.symm (b)))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))) (sub_eq_zero.mp hh).symm
  have h2_26 : v2 ≠ v26 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v2,v26,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T (a)) + (-1 : ℤ) • (b))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(-1 : ℤ) • (T (a)) + (-1 : ℤ) • (b)) (show (2,(-1 : ℤ) • (T (a)) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))) (sub_eq_zero.mp hh).symm
  have h2_28 : v2 ≠ v28 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v2,v28,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (a))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (a)) (show (1,(-1 : ℤ) • (a)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))) (sub_eq_zero.mp hh).symm
  have h3_11 : v3 ≠ v11 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he)
    simp only [v3,v11,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (b))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (b)) (show (1,(1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))) (sub_eq_zero.mp hh).symm
  have h3_15 : v3 ≠ v15 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he.symm)
    simp only [v15,v3,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b)) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))) (sub_eq_zero.mp hh).symm
  have h3_21 : v3 ≠ v21 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he)
    simp only [v3,v21,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (-1 : ℤ) • (T.symm (T.symm (b))))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (-1 : ℤ) • (T.symm (T.symm (b)))) (show (1,(1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (-1 : ℤ) • (T.symm (T.symm (b)))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))) (sub_eq_zero.mp hh).symm
  have h3_25 : v3 ≠ v25 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he)
    simp only [v3,v25,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T (a)) + (-1 : ℤ) • (b))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(-1 : ℤ) • (T (a)) + (-1 : ℤ) • (b)) (show (2,(-1 : ℤ) • (T (a)) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))) (sub_eq_zero.mp hh).symm
  have h3_27 : v3 ≠ v27 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he)
    simp only [v3,v27,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (a))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (a)) (show (1,(-1 : ℤ) • (a)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))) (sub_eq_zero.mp hh).symm
  have h4_14 : v4 ≠ v14 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he.symm)
    simp only [v14,v4,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b)) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))) (sub_eq_zero.mp hh).symm
  have h4_26 : v4 ≠ v26 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he)
    simp only [v4,v26,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (a))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (a)) (show (1,(-1 : ℤ) • (a)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))) (sub_eq_zero.mp hh).symm
  have h5_13 : v5 ≠ v13 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he.symm)
    simp only [v13,v5,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b)) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))) (sub_eq_zero.mp hh).symm
  have h5_15 : v5 ≠ v15 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he.symm)
    simp only [v15,v5,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) (show (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))) (sub_eq_zero.mp hh).symm
  have h5_19 : v5 ≠ v19 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he.symm)
    simp only [v19,v5,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))) (sub_eq_zero.mp hh).symm
  have h5_25 : v5 ≠ v25 := by
    intro he
    have h := congrArg (fun v : F => T.symm (T.symm (v))) (sub_eq_zero.mpr he)
    simp only [v5,v25,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (a))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (a)) (show (1,(-1 : ℤ) • (a)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))) (sub_eq_zero.mp hh).symm
  have h5_29 : v5 ≠ v29 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he.symm)
    simp only [v29,v5,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) (show (1,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))) (sub_eq_zero.mp hh).symm
  have h6_12 : v6 ≠ v12 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he.symm)
    simp only [v12,v6,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b)) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))) (sub_eq_zero.mp hh).symm
  have h6_14 : v6 ≠ v14 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he.symm)
    simp only [v14,v6,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) (show (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))) (sub_eq_zero.mp hh).symm
  have h6_20 : v6 ≠ v20 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he.symm)
    simp only [v20,v6,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))) (sub_eq_zero.mp hh).symm
  have h6_28 : v6 ≠ v28 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he.symm)
    simp only [v28,v6,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) (show (1,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))) (sub_eq_zero.mp hh).symm
  have h7_11 : v7 ≠ v11 := by
    intro he
    have h := congrArg (fun v : F => T.symm (T.symm (v))) (sub_eq_zero.mpr he.symm)
    simp only [v11,v7,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b)) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))) (sub_eq_zero.mp hh).symm
  have h7_13 : v7 ≠ v13 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he.symm)
    simp only [v13,v7,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) (show (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))) (sub_eq_zero.mp hh).symm
  have h7_15 : v7 ≠ v15 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he.symm)
    simp only [v15,v7,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)) + (-1 : ℤ) • (T (T (b))))-gapExpr T 3 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (3,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)) + (-1 : ℤ) • (T (T (b)))) (show (3,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)) + (-1 : ℤ) • (T (T (b)))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))) (sub_eq_zero.mp hh).symm
  have h7_19 : v7 ≠ v19 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he.symm)
    simp only [v19,v7,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) (show (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))) (sub_eq_zero.mp hh).symm
  have h7_21 : v7 ≠ v21 := by
    intro he
    have h := congrArg (fun v : F => T.symm (T.symm (v))) (sub_eq_zero.mpr he.symm)
    simp only [v21,v7,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))) (sub_eq_zero.mp hh).symm
  have h7_27 : v7 ≠ v27 := by
    intro he
    have h := congrArg (fun v : F => T.symm (T.symm (v))) (sub_eq_zero.mpr he.symm)
    simp only [v27,v7,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) (show (1,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))) (sub_eq_zero.mp hh).symm
  have h7_29 : v7 ≠ v29 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he.symm)
    simp only [v29,v7,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) (show (2,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_self)) (sub_eq_zero.mp hh).symm
  have h8_16 : v8 ≠ v16 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he.symm)
    simp only [v16,v8,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)) + (-1 : ℤ) • (T (T (b))))-gapExpr T 3 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (3,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)) + (-1 : ℤ) • (T (T (b)))) (show (3,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)) + (-1 : ℤ) • (T (T (b)))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))) (sub_eq_zero.mp hh).symm
  have h8_18 : v8 ≠ v18 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he.symm)
    simp only [v18,v8,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) (show (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))) (sub_eq_zero.mp hh).symm
  have h8_22 : v8 ≠ v22 := by
    intro he
    have h := congrArg (fun v : F => T.symm (T.symm (v))) (sub_eq_zero.mpr he.symm)
    simp only [v22,v8,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))) (sub_eq_zero.mp hh).symm
  have h8_30 : v8 ≠ v30 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he.symm)
    simp only [v30,v8,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) (show (2,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_self)) (sub_eq_zero.mp hh).symm
  have h9_17 : v9 ≠ v17 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he.symm)
    simp only [v17,v9,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) (show (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))) (sub_eq_zero.mp hh).symm
  have h9_31 : v9 ≠ v31 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he.symm)
    simp only [v31,v9,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) (show (2,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_self)) (sub_eq_zero.mp hh).symm
  have h10_16 : v10 ≠ v16 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he.symm)
    simp only [v16,v10,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) (show (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))) (sub_eq_zero.mp hh).symm
  have h10_18 : v10 ≠ v18 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he.symm)
    simp only [v18,v10,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))) (sub_eq_zero.mp hh).symm
  have h10_24 : v10 ≠ v24 := by
    intro he
    have h := congrArg (fun v : F => T.symm (T.symm (v))) (sub_eq_zero.mpr he)
    simp only [v10,v24,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b))))) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b))))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))) (sub_eq_zero.mp hh).symm
  have h10_30 : v10 ≠ v30 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he.symm)
    simp only [v30,v10,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) (show (1,(1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))) (sub_eq_zero.mp hh).symm
  have h11_19 : v11 ≠ v19 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he.symm)
    simp only [v19,v11,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))) (sub_eq_zero.mp hh).symm
  have h11_25 : v11 ≠ v25 := by
    intro he
    have h := congrArg (fun v : F => T.symm (T.symm (v))) (sub_eq_zero.mpr he)
    simp only [v11,v25,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b))))) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b))))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))) (sub_eq_zero.mp hh).symm
  have h11_29 : v11 ≠ v29 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he.symm)
    simp only [v29,v11,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) (show (1,(1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))) (sub_eq_zero.mp hh).symm
  have h12_26 : v12 ≠ v26 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he)
    simp only [v12,v26,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b))))) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b))))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))) (sub_eq_zero.mp hh).symm
  have h13_21 : v13 ≠ v21 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he)
    simp only [v13,v21,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (T.symm (b))))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (T.symm (b)))) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (T.symm (b)))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))) (sub_eq_zero.mp hh).symm
  have h13_25 : v13 ≠ v25 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he)
    simp only [v13,v25,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b)) (show (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))) (sub_eq_zero.mp hh).symm
  have h13_27 : v13 ≠ v27 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he)
    simp only [v13,v27,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b))))) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b))))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))) (sub_eq_zero.mp hh).symm
  have h14_20 : v14 ≠ v20 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v14,v20,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (T.symm (b))))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (T.symm (b)))) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (T.symm (b)))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))) (sub_eq_zero.mp hh).symm
  have h14_26 : v14 ≠ v26 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v14,v26,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b)) (show (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))) (sub_eq_zero.mp hh).symm
  have h14_28 : v14 ≠ v28 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v14,v28,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b))))) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b))))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))) (sub_eq_zero.mp hh).symm
  have h15_19 : v15 ≠ v19 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v15,v19,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (T.symm (b))))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (T.symm (b)))) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (T.symm (b)))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))) (sub_eq_zero.mp hh).symm
  have h15_21 : v15 ≠ v21 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v15,v21,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) (show (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))) (sub_eq_zero.mp hh).symm
  have h15_25 : v15 ≠ v25 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v15,v25,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (T (T (a))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)))-gapExpr T 3 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (3,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (T (T (a))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) (show (3,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (T (T (a))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))))) (sub_eq_zero.mp hh).symm
  have h15_27 : v15 ≠ v27 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v15,v27,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b)) (show (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))) (sub_eq_zero.mp hh).symm
  have h15_29 : v15 ≠ v29 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v15,v29,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b))))) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b))))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))) (sub_eq_zero.mp hh).symm
  have h16_22 : v16 ≠ v22 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v16,v22,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) (show (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))) (sub_eq_zero.mp hh).symm
  have h16_24 : v16 ≠ v24 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v16,v24,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (T (T (a))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)))-gapExpr T 3 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (3,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (T (T (a))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) (show (3,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (T (T (a))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))))) (sub_eq_zero.mp hh).symm
  have h16_30 : v16 ≠ v30 := by
    intro he
    have h := congrArg (fun v : F => v) (sub_eq_zero.mpr he)
    simp only [v16,v30,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b))))) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b))))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))) (sub_eq_zero.mp hh).symm
  have h17_23 : v17 ≠ v23 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he)
    simp only [v17,v23,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) (show (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))) (sub_eq_zero.mp hh).symm
  have h18_22 : v18 ≠ v22 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he)
    simp only [v18,v22,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b)))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b))) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))))) (sub_eq_zero.mp hh).symm
  have h18_24 : v18 ≠ v24 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he)
    simp only [v18,v24,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) (show (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))) (sub_eq_zero.mp hh).symm
  have h19_25 : v19 ≠ v25 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he)
    simp only [v19,v25,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) (show (2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))) (sub_eq_zero.mp hh).symm
  have h19_27 : v19 ≠ v27 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he)
    simp only [v19,v27,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b))) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))))))) (sub_eq_zero.mp hh).symm
  have h20_26 : v20 ≠ v26 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he)
    simp only [v20,v26,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b))) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))))))) (sub_eq_zero.mp hh).symm
  have h21_25 : v21 ≠ v25 := by
    intro he
    have h := congrArg (fun v : F => T.symm (T.symm (v))) (sub_eq_zero.mpr he)
    simp only [v21,v25,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b))) (show (1,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))))))) (sub_eq_zero.mp hh).symm
  have h21_29 : v21 ≠ v29 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he.symm)
    simp only [v29,v21,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b)))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b))) (show (1,(1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))))))) (sub_eq_zero.mp hh).symm
  have h22_30 : v22 ≠ v30 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he.symm)
    simp only [v30,v22,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b)))-gapExpr T 1 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (1,(1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b))) (show (1,(1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b))) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))))))) (sub_eq_zero.mp hh).symm
  have h23_31 : v23 ≠ v31 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he.symm)
    simp only [v31,v23,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) (show (2,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))) (sub_eq_zero.mp hh).symm
  have h24_30 : v24 ≠ v30 := by
    intro he
    have h := congrArg (fun v : F => T.symm (v)) (sub_eq_zero.mpr he.symm)
    simp only [v30,v24,map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero] at h
    have hh : ((1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b))-gapExpr T 2 x=0 := by
      simp [gapExpr] <;> convert h using 1 <;> abel
    exact avoid (2,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) (show (2,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) ∈ laurentRows T a b from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))) (sub_eq_zero.mp hh).symm
  refine ⟨L false v0,[R true v1,L true v2,R true v3,L true v4,R true v5,L true v6,R true v7,L false v8,R false v9,L false v10,R true v11,L true v12,R true v13,L true v14,R true v15,L false v16,R false v17,L false v18,R true v19,L true v20,R true v21,L false v22,R false v23,L false v24,R true v25,L true v26,R true v27,L true v28,R true v29,L false v30,R false v31],rfl,?_,?_⟩
  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,h0_16,h1_15,h2_14,h3_13,h3_19,h3_29,h4_12,h4_20,h4_28,h5_11,h5_21,h5_27,h6_26,h7_25,h8_24,h9_23,h10_22,h11_21,h11_27,h12_20,h12_28,h13_19,h13_29,h17_31,h18_30,h19_29,h20_28,h21_27,h1_3,h1_5,h2_4,h2_6,h3_5,h3_7,h4_6,h5_7,h8_10,h11_13,h11_15,h12_14,h13_15,h16_18,h19_21,h22_24,h25_27,h25_29,h26_28,h27_29,h0_8,h0_10,h0_18,h0_22,h0_24,h0_30,h1_7,h1_11,h1_13,h1_19,h1_21,h1_25,h1_27,h1_29,h2_12,h2_20,h2_26,h2_28,h3_11,h3_15,h3_21,h3_25,h3_27,h4_14,h4_26,h5_13,h5_15,h5_19,h5_25,h5_29,h6_12,h6_14,h6_20,h6_28,h7_11,h7_13,h7_15,h7_19,h7_21,h7_27,h7_29,h8_16,h8_18,h8_22,h8_30,h9_17,h9_31,h10_16,h10_18,h10_24,h10_30,h11_19,h11_25,h11_29,h12_26,h13_21,h13_25,h13_27,h14_20,h14_26,h14_28,h15_19,h15_21,h15_25,h15_27,h15_29,h16_22,h16_24,h16_30,h17_23,h18_22,h18_24,h19_25,h19_27,h20_26,h21_25,h21_29,h22_30,h23_31,h24_30]
  · exact .step e0 (.step e1 (.step e2 (.step e3 (.step e4 (.step e5 (.step e6 (.step e7 (.step e8 (.step e9 (.step e10 (.step e11 (.step e12 (.step e13 (.step e14 (.step e15 (.step e16 (.step e17 (.step e18 (.step e19 (.step e20 (.step e21 (.step e22 (.step e23 (.step e24 (.step e25 (.step e26 (.step e27 (.step e28 (.step e29 (.step e30 (.edge e31)))))))))))))))))))))))))))))))
#print axioms w32_of_laurent_avoid
end OrderTwoSlit.General
