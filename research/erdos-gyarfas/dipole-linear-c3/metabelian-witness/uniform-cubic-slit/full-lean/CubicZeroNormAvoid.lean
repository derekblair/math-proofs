import CubicDifference
set_option linter.unusedSimpArgs false

namespace OrderTwoSlit
open OrderTwoRecover

variable {F Q : Type*} [AddCommGroup F] [AddCommGroup Q]
variable (T : F ≃+ F) (P : F →+ Q) (a b x : F)
variable (hc : ∀ z, cub T z = z)
variable (ha : T (T a) = -(a + T a)) (hb : T (T b) = -(b + T b))
variable (hP : ∀ z, P (T z) = P z)
variable (hne : T (b-a) ≠ b-a)
variable (hhalf : Function.Injective (fun z : F => z+z))

include x hc ha hb hP hne hhalf in
set_option maxHeartbeats 0 in
theorem zero_norm_c32_avoiding_four
    (hsep : ∀ i j : ℤ, ((i%3=0 ∧ j%3≠0) ∨ (i%3≠0 ∧ j%3=0)) → i • P a + j • P b ≠ 0)
    (avoid : ∀ j : Fin 4, difference T x ≠ [((-1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b)),((-3 : ℤ) • (a) + (-2 : ℤ) • (T a) + (2 : ℤ) • (b) + (2 : ℤ) • (T b)),((-2 : ℤ) • (a) + (-3 : ℤ) • (T a) + (1 : ℤ) • (b) + (3 : ℤ) • (T b)),((-2 : ℤ) • (T a) + (-1 : ℤ) • (b) + (2 : ℤ) • (T b))][j]) :
    HasCycle (affine T a) (affine T b) 32 := by
  have h3 (z : F) : T (T (T z)) = z := hc z
  have hTI (z : F) : T.symm z = T (T z) := by
    apply T.injective
    rw [T.apply_symm_apply, h3]
  have hd : b-a ≠ 0 := by
    intro h
    apply hne
    rw [h,map_zero]
  have hdd : (b-a)+(b-a) ≠ 0 := by
    intro h
    exact hd (hhalf (by simpa using h))

  let v0 : F := x + (0)
  let v1 : F := x + (0)
  let v2 : F := T (T x) + ((1 : ℤ) • (a) + (1 : ℤ) • (T a))
  let v3 : F := T (T x) + ((1 : ℤ) • (a) + (1 : ℤ) • (T a))
  let v4 : F := T x + ((1 : ℤ) • (a))
  let v5 : F := T x + ((1 : ℤ) • (a))
  let v6 : F := T x + ((1 : ℤ) • (a))
  let v7 : F := T (T x) + ((1 : ℤ) • (T a) + (1 : ℤ) • (b))
  let v8 : F := T (T x) + ((1 : ℤ) • (T a) + (1 : ℤ) • (b))
  let v9 : F := T (T x) + ((1 : ℤ) • (T a) + (1 : ℤ) • (b))
  let v10 : F := T x + ((2 : ℤ) • (a) + (1 : ℤ) • (T a) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b))
  let v11 : F := T x + ((2 : ℤ) • (a) + (1 : ℤ) • (T a) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b))
  let v12 : F := T x + ((2 : ℤ) • (a) + (1 : ℤ) • (T a) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b))
  let v13 : F := T (T x) + ((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (2 : ℤ) • (b))
  let v14 : F := T (T x) + ((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (2 : ℤ) • (b))
  let v15 : F := x + ((-2 : ℤ) • (T a) + (2 : ℤ) • (T b))
  let v16 : F := x + ((-2 : ℤ) • (T a) + (2 : ℤ) • (T b))
  let v17 : F := x + ((-2 : ℤ) • (T a) + (2 : ℤ) • (T b))
  let v18 : F := x + ((-2 : ℤ) • (T a) + (2 : ℤ) • (T b))
  let v19 : F := T x + ((2 : ℤ) • (a) + (2 : ℤ) • (T a) + (-1 : ℤ) • (b) + (-2 : ℤ) • (T b))
  let v20 : F := T x + ((2 : ℤ) • (a) + (2 : ℤ) • (T a) + (-1 : ℤ) • (b) + (-2 : ℤ) • (T b))
  let v21 : F := T (T x) + ((-1 : ℤ) • (a) + (2 : ℤ) • (b) + (1 : ℤ) • (T b))
  let v22 : F := T (T x) + ((-1 : ℤ) • (a) + (2 : ℤ) • (b) + (1 : ℤ) • (T b))
  let v23 : F := T (T x) + ((-1 : ℤ) • (a) + (2 : ℤ) • (b) + (1 : ℤ) • (T b))
  let v24 : F := T x + ((1 : ℤ) • (a) + (1 : ℤ) • (T a) + (-1 : ℤ) • (T b))
  let v25 : F := T x + ((1 : ℤ) • (a) + (1 : ℤ) • (T a) + (-1 : ℤ) • (T b))
  let v26 : F := T x + ((1 : ℤ) • (a) + (1 : ℤ) • (T a) + (-1 : ℤ) • (T b))
  let v27 : F := T (T x) + ((1 : ℤ) • (b) + (1 : ℤ) • (T b))
  let v28 : F := T (T x) + ((1 : ℤ) • (b) + (1 : ℤ) • (T b))
  let v29 : F := T (T x) + ((1 : ℤ) • (b) + (1 : ℤ) • (T b))
  let v30 : F := T (T x) + ((1 : ℤ) • (b) + (1 : ℤ) • (T b))
  let v31 : F := x + (0)
  let v32 : F := x + (0)
  have hret : v32 = v0 := by rfl
  have e0 : Edge (affine T a) (affine T b) (L false (v0)) (R false (v1)) := by
    have h : v1 = v0 := by rfl
    rw [h]
    exact Edge.idEdge _ v0
  have e1 : Edge (affine T a) (affine T b) (R false (v1)) (L false (v2)) := by
    have h : T v2 + a = v1 := by
      simp only [v2,v1,map_add,map_neg,map_zsmul,map_zero,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
    rw [← h]
    exact Edge.inv (Edge.marked0 (v2))
  have e2 : Edge (affine T a) (affine T b) (L false (v2)) (R false (v3)) := by
    have h : v3 = v2 := by rfl
    rw [h]
    exact Edge.idEdge _ v2
  have e3 : Edge (affine T a) (affine T b) (R false (v3)) (L false (v4)) := by
    have h : T v4 + a = v3 := by
      simp only [v4,v3,map_add,map_neg,map_zsmul,map_zero,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
    rw [← h]
    exact Edge.inv (Edge.marked0 (v4))
  have e4 : Edge (affine T a) (affine T b) (L false (v4)) (R true (v5)) := by
    have h : v5 = v4 := by rfl
    rw [h]
    exact Edge.cross0 v4
  have e5 : Edge (affine T a) (affine T b) (R true (v5)) (L true (v6)) := by
    have h : v6 = v5 := by rfl
    rw [h]
    exact Edge.inv (Edge.idEdge _ v5)
  have e6 : Edge (affine T a) (affine T b) (L true (v6)) (R true (v7)) := by
    have h : T v6 + b = v7 := by
      simp only [v6,v7,map_add,map_neg,map_zsmul,map_zero,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
    rw [← h]
    exact Edge.marked1 (v6)
  have e7 : Edge (affine T a) (affine T b) (R true (v7)) (L false (v8)) := by
    have h : v8 = v7 := by rfl
    rw [h]
    exact Edge.inv (Edge.cross0 v7)
  have e8 : Edge (affine T a) (affine T b) (L false (v8)) (R false (v9)) := by
    have h : v9 = v8 := by rfl
    rw [h]
    exact Edge.idEdge _ v8
  have e9 : Edge (affine T a) (affine T b) (R false (v9)) (L false (v10)) := by
    have h : T v10 + a = v9 := by
      simp only [v10,v9,map_add,map_neg,map_zsmul,map_zero,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
    rw [← h]
    exact Edge.inv (Edge.marked0 (v10))
  have e10 : Edge (affine T a) (affine T b) (L false (v10)) (R true (v11)) := by
    have h : v11 = v10 := by rfl
    rw [h]
    exact Edge.cross0 v10
  have e11 : Edge (affine T a) (affine T b) (R true (v11)) (L true (v12)) := by
    have h : v12 = v11 := by rfl
    rw [h]
    exact Edge.inv (Edge.idEdge _ v11)
  have e12 : Edge (affine T a) (affine T b) (L true (v12)) (R true (v13)) := by
    have h : T v12 + b = v13 := by
      simp only [v12,v13,map_add,map_neg,map_zsmul,map_zero,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
    rw [← h]
    exact Edge.marked1 (v12)
  have e13 : Edge (affine T a) (affine T b) (R true (v13)) (L false (v14)) := by
    have h : v14 = v13 := by rfl
    rw [h]
    exact Edge.inv (Edge.cross0 v13)
  have e14 : Edge (affine T a) (affine T b) (L false (v14)) (R false (v15)) := by
    have h : T v14 + a = v15 := by
      simp only [v14,v15,map_add,map_neg,map_zsmul,map_zero,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
    rw [← h]
    exact Edge.marked0 (v14)
  have e15 : Edge (affine T a) (affine T b) (R false (v15)) (L false (v16)) := by
    have h : v16 = v15 := by rfl
    rw [h]
    exact Edge.inv (Edge.idEdge _ v15)
  have e16 : Edge (affine T a) (affine T b) (L false (v16)) (R true (v17)) := by
    have h : v17 = v16 := by rfl
    rw [h]
    exact Edge.cross0 v16
  have e17 : Edge (affine T a) (affine T b) (R true (v17)) (L true (v18)) := by
    have h : v18 = v17 := by rfl
    rw [h]
    exact Edge.inv (Edge.idEdge _ v17)
  have e18 : Edge (affine T a) (affine T b) (L true (v18)) (R true (v19)) := by
    have h : T v18 + b = v19 := by
      simp only [v18,v19,map_add,map_neg,map_zsmul,map_zero,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
    rw [← h]
    exact Edge.marked1 (v18)
  have e19 : Edge (affine T a) (affine T b) (R true (v19)) (L false (v20)) := by
    have h : v20 = v19 := by rfl
    rw [h]
    exact Edge.inv (Edge.cross0 v19)
  have e20 : Edge (affine T a) (affine T b) (L false (v20)) (R false (v21)) := by
    have h : T v20 + a = v21 := by
      simp only [v20,v21,map_add,map_neg,map_zsmul,map_zero,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
    rw [← h]
    exact Edge.marked0 (v20)
  have e21 : Edge (affine T a) (affine T b) (R false (v21)) (L false (v22)) := by
    have h : v22 = v21 := by rfl
    rw [h]
    exact Edge.inv (Edge.idEdge _ v21)
  have e22 : Edge (affine T a) (affine T b) (L false (v22)) (R true (v23)) := by
    have h : v23 = v22 := by rfl
    rw [h]
    exact Edge.cross0 v22
  have e23 : Edge (affine T a) (affine T b) (R true (v23)) (L true (v24)) := by
    have h : T v24 + b = v23 := by
      simp only [v24,v23,map_add,map_neg,map_zsmul,map_zero,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
    rw [← h]
    exact Edge.inv (Edge.marked1 (v24))
  have e24 : Edge (affine T a) (affine T b) (L true (v24)) (R true (v25)) := by
    have h : v25 = v24 := by rfl
    rw [h]
    exact Edge.idEdge _ v24
  have e25 : Edge (affine T a) (affine T b) (R true (v25)) (L false (v26)) := by
    have h : v26 = v25 := by rfl
    rw [h]
    exact Edge.inv (Edge.cross0 v25)
  have e26 : Edge (affine T a) (affine T b) (L false (v26)) (R false (v27)) := by
    have h : T v26 + a = v27 := by
      simp only [v26,v27,map_add,map_neg,map_zsmul,map_zero,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
    rw [← h]
    exact Edge.marked0 (v26)
  have e27 : Edge (affine T a) (affine T b) (R false (v27)) (L false (v28)) := by
    have h : v28 = v27 := by rfl
    rw [h]
    exact Edge.inv (Edge.idEdge _ v27)
  have e28 : Edge (affine T a) (affine T b) (L false (v28)) (R true (v29)) := by
    have h : v29 = v28 := by rfl
    rw [h]
    exact Edge.cross0 v28
  have e29 : Edge (affine T a) (affine T b) (R true (v29)) (L true (v30)) := by
    have h : v30 = v29 := by rfl
    rw [h]
    exact Edge.inv (Edge.idEdge _ v29)
  have e30 : Edge (affine T a) (affine T b) (L true (v30)) (R true (v31)) := by
    have h : T v30 + b = v31 := by
      simp only [v30,v31,map_add,map_neg,map_zsmul,map_zero,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
    rw [← h]
    exact Edge.marked1 (v30)
  have e31 : Edge (affine T a) (affine T b) (R true (v31)) (L false (v32)) := by
    have h : v32 = v31 := by rfl
    rw [h]
    exact Edge.inv (Edge.cross0 v31)
  have h_0_16 : v0 ≠ v16 := by
    intro he
    have h0 : T ((b-a)+(b-a)) = 0 := by
      calc
        _ = v16 - v0 := by simp only [id,v0,v16,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (hdd) (T.injective (by simpa using h0))
  have h_1_15 : v1 ≠ v15 := by
    intro he
    have h0 : T ((b-a)+(b-a)) = 0 := by
      calc
        _ = v15 - v1 := by simp only [id,v1,v15,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (hdd) (T.injective (by simpa using h0))
  have h_2_8 : v2 ≠ v8 := by
    intro he
    have h0 : id (b-a) = 0 := by
      calc
        _ = v8 - v2 := by simp only [id,v2,v8,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (hd) (h0)
  have h_2_14 : v2 ≠ v14 := by
    intro he
    have h0 : id ((b-a)+(b-a)) = 0 := by
      calc
        _ = v14 - v2 := by simp only [id,v2,v14,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (hdd) (h0)
  have h_2_22 : v2 ≠ v22 := by
    intro he
    have h0 : (fun y => T (T y)) (T (b-a)-(b-a)) = 0 := by
      calc
        _ = v22 - v2 := by simp only [id,v2,v22,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (sub_ne_zero.mpr hne) (T.injective (T.injective (by simpa using h0)))
  have h_2_28 : v2 ≠ v28 := by
    intro he
    have h0 : (fun y => T (T y)) (b-a) = 0 := by
      calc
        _ = v2 - v28 := by simp only [id,v2,v28,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he
    exact (hd) (T.injective (T.injective (by simpa using h0)))
  have h_3_9 : v3 ≠ v9 := by
    intro he
    have h0 : id (b-a) = 0 := by
      calc
        _ = v9 - v3 := by simp only [id,v3,v9,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (hd) (h0)
  have h_3_21 : v3 ≠ v21 := by
    intro he
    have h0 : (fun y => T (T y)) (T (b-a)-(b-a)) = 0 := by
      calc
        _ = v21 - v3 := by simp only [id,v3,v21,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (sub_ne_zero.mpr hne) (T.injective (T.injective (by simpa using h0)))
  have h_3_27 : v3 ≠ v27 := by
    intro he
    have h0 : (fun y => T (T y)) (b-a) = 0 := by
      calc
        _ = v3 - v27 := by simp only [id,v3,v27,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he
    exact (hd) (T.injective (T.injective (by simpa using h0)))
  have h_4_10 : v4 ≠ v10 := by
    intro he
    have h0 : (fun y => T (T y)) (b-a) = 0 := by
      calc
        _ = v10 - v4 := by simp only [id,v4,v10,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (hd) (T.injective (T.injective (by simpa using h0)))
  have h_4_20 : v4 ≠ v20 := by
    intro he
    have h0 : T (T (b-a)-(b-a)) = 0 := by
      calc
        _ = v20 - v4 := by simp only [id,v4,v20,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (sub_ne_zero.mpr hne) (T.injective (by simpa using h0))
  have h_4_26 : v4 ≠ v26 := by
    intro he
    have h0 : T (b-a) = 0 := by
      calc
        _ = v4 - v26 := by simp only [id,v4,v26,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he
    exact (hd) (T.injective (by simpa using h0))
  have h_5_11 : v5 ≠ v11 := by
    intro he
    have h0 : (fun y => T (T y)) (b-a) = 0 := by
      calc
        _ = v11 - v5 := by simp only [id,v5,v11,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (hd) (T.injective (T.injective (by simpa using h0)))
  have h_5_19 : v5 ≠ v19 := by
    intro he
    have h0 : T (T (b-a)-(b-a)) = 0 := by
      calc
        _ = v19 - v5 := by simp only [id,v5,v19,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (sub_ne_zero.mpr hne) (T.injective (by simpa using h0))
  have h_5_25 : v5 ≠ v25 := by
    intro he
    have h0 : T (b-a) = 0 := by
      calc
        _ = v5 - v25 := by simp only [id,v5,v25,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he
    exact (hd) (T.injective (by simpa using h0))
  have h_6_12 : v6 ≠ v12 := by
    intro he
    have h0 : (fun y => T (T y)) (b-a) = 0 := by
      calc
        _ = v12 - v6 := by simp only [id,v6,v12,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (hd) (T.injective (T.injective (by simpa using h0)))
  have h_6_24 : v6 ≠ v24 := by
    intro he
    have h0 : T (b-a) = 0 := by
      calc
        _ = v6 - v24 := by simp only [id,v6,v24,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he
    exact (hd) (T.injective (by simpa using h0))
  have h_7_13 : v7 ≠ v13 := by
    intro he
    have h0 : id (b-a) = 0 := by
      calc
        _ = v13 - v7 := by simp only [id,v7,v13,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (hd) (h0)
  have h_7_23 : v7 ≠ v23 := by
    intro he
    have h0 : (fun y => T (T y)) (b-a) = 0 := by
      calc
        _ = v7 - v23 := by simp only [id,v7,v23,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he
    exact (hd) (T.injective (T.injective (by simpa using h0)))
  have h_7_29 : v7 ≠ v29 := by
    intro he
    have h0 : T (b-a) = 0 := by
      calc
        _ = v29 - v7 := by simp only [id,v7,v29,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (hd) (T.injective (by simpa using h0))
  have h_8_14 : v8 ≠ v14 := by
    intro he
    have h0 : id (b-a) = 0 := by
      calc
        _ = v14 - v8 := by simp only [id,v8,v14,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (hd) (h0)
  have h_8_22 : v8 ≠ v22 := by
    intro he
    have h0 : (fun y => T (T y)) (b-a) = 0 := by
      calc
        _ = v8 - v22 := by simp only [id,v8,v22,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he
    exact (hd) (T.injective (T.injective (by simpa using h0)))
  have h_8_28 : v8 ≠ v28 := by
    intro he
    have h0 : T (b-a) = 0 := by
      calc
        _ = v28 - v8 := by simp only [id,v8,v28,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (hd) (T.injective (by simpa using h0))
  have h_9_21 : v9 ≠ v21 := by
    intro he
    have h0 : (fun y => T (T y)) (b-a) = 0 := by
      calc
        _ = v9 - v21 := by simp only [id,v9,v21,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he
    exact (hd) (T.injective (T.injective (by simpa using h0)))
  have h_9_27 : v9 ≠ v27 := by
    intro he
    have h0 : T (b-a) = 0 := by
      calc
        _ = v27 - v9 := by simp only [id,v9,v27,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (hd) (T.injective (by simpa using h0))
  have h_10_20 : v10 ≠ v20 := by
    intro he
    have h0 : T (b-a) = 0 := by
      calc
        _ = v10 - v20 := by simp only [id,v10,v20,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he
    exact (hd) (T.injective (by simpa using h0))
  have h_10_26 : v10 ≠ v26 := by
    intro he
    have h0 : id (b-a) = 0 := by
      calc
        _ = v26 - v10 := by simp only [id,v10,v26,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (hd) (h0)
  have h_11_19 : v11 ≠ v19 := by
    intro he
    have h0 : T (b-a) = 0 := by
      calc
        _ = v11 - v19 := by simp only [id,v11,v19,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he
    exact (hd) (T.injective (by simpa using h0))
  have h_11_25 : v11 ≠ v25 := by
    intro he
    have h0 : id (b-a) = 0 := by
      calc
        _ = v25 - v11 := by simp only [id,v11,v25,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (hd) (h0)
  have h_12_24 : v12 ≠ v24 := by
    intro he
    have h0 : id (b-a) = 0 := by
      calc
        _ = v24 - v12 := by simp only [id,v12,v24,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (hd) (h0)
  have h_13_23 : v13 ≠ v23 := by
    intro he
    have h0 : T (b-a) = 0 := by
      calc
        _ = v23 - v13 := by simp only [id,v13,v23,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (hd) (T.injective (by simpa using h0))
  have h_13_29 : v13 ≠ v29 := by
    intro he
    have h0 : id (T (b-a)-(b-a)) = 0 := by
      calc
        _ = v29 - v13 := by simp only [id,v13,v29,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (sub_ne_zero.mpr hne) (h0)
  have h_14_22 : v14 ≠ v22 := by
    intro he
    have h0 : T (b-a) = 0 := by
      calc
        _ = v22 - v14 := by simp only [id,v14,v22,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (hd) (T.injective (by simpa using h0))
  have h_14_28 : v14 ≠ v28 := by
    intro he
    have h0 : id (T (b-a)-(b-a)) = 0 := by
      calc
        _ = v28 - v14 := by simp only [id,v14,v28,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (sub_ne_zero.mpr hne) (h0)
  have h_17_31 : v17 ≠ v31 := by
    intro he
    have h0 : T ((b-a)+(b-a)) = 0 := by
      calc
        _ = v17 - v31 := by simp only [id,v17,v31,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he
    exact (hdd) (T.injective (by simpa using h0))
  have h_19_25 : v19 ≠ v25 := by
    intro he
    have h0 : (fun y => T (T y)) (b-a) = 0 := by
      calc
        _ = v19 - v25 := by simp only [id,v19,v25,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he
    exact (hd) (T.injective (T.injective (by simpa using h0)))
  have h_20_26 : v20 ≠ v26 := by
    intro he
    have h0 : (fun y => T (T y)) (b-a) = 0 := by
      calc
        _ = v20 - v26 := by simp only [id,v20,v26,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he
    exact (hd) (T.injective (T.injective (by simpa using h0)))
  have h_21_27 : v21 ≠ v27 := by
    intro he
    have h0 : id (b-a) = 0 := by
      calc
        _ = v21 - v27 := by simp only [id,v21,v27,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he
    exact (hd) (h0)
  have h_22_28 : v22 ≠ v28 := by
    intro he
    have h0 : id (b-a) = 0 := by
      calc
        _ = v22 - v28 := by simp only [id,v22,v28,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he
    exact (hd) (h0)
  have h_23_29 : v23 ≠ v29 := by
    intro he
    have h0 : id (b-a) = 0 := by
      calc
        _ = v23 - v29 := by simp only [id,v23,v29,map_add,map_sub,h3]; simp (config := { failIfUnchanged := false }) only [ha,hb]; abel
        _ = 0 := sub_eq_zero.mpr he
    exact (hd) (h0)
  have h_0_2 : v0 ≠ v2 := by
    intro he
    apply hsep (-2) (0) (by decide)
    have h := congrArg P he
    simp only [v0,v2,map_add,map_zsmul,hP] at h
    calc
      _ = P v0 - P v2 := by simp only [v0,v2,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_0_4 : v0 ≠ v4 := by
    intro he
    apply hsep (-1) (0) (by decide)
    have h := congrArg P he
    simp only [v0,v4,map_add,map_zsmul,hP] at h
    calc
      _ = P v0 - P v4 := by simp only [v0,v4,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_0_8 : v0 ≠ v8 := by
    intro he
    apply avoid ⟨0,by decide⟩
    change difference T x = (-1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b)
    have h := congrArg T (sub_eq_zero.mpr he.symm)
    simp only [id,v8,v0,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_0_10 : v0 ≠ v10 := by
    intro he
    apply hsep (-3) (2) (by decide)
    have h := congrArg P he
    simp only [v0,v10,map_add,map_zsmul,hP] at h
    calc
      _ = P v0 - P v10 := by simp only [v0,v10,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_0_14 : v0 ≠ v14 := by
    intro he
    apply hsep (0) (-2) (by decide)
    have h := congrArg P he
    simp only [v0,v14,map_add,map_zsmul,hP] at h
    calc
      _ = P v0 - P v14 := by simp only [v0,v14,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_0_20 : v0 ≠ v20 := by
    intro he
    apply hsep (-4) (3) (by decide)
    have h := congrArg P he
    simp only [v0,v20,map_add,map_zsmul,hP] at h
    calc
      _ = P v0 - P v20 := by simp only [v0,v20,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_0_22 : v0 ≠ v22 := by
    intro he
    apply hsep (1) (-3) (by decide)
    have h := congrArg P he
    simp only [v0,v22,map_add,map_zsmul,hP] at h
    calc
      _ = P v0 - P v22 := by simp only [v0,v22,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_0_26 : v0 ≠ v26 := by
    intro he
    apply avoid ⟨0,by decide⟩
    change difference T x = (-1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b)
    have h := congrArg id (sub_eq_zero.mpr he)
    simp only [id,v0,v26,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_0_28 : v0 ≠ v28 := by
    intro he
    apply hsep (0) (-2) (by decide)
    have h := congrArg P he
    simp only [v0,v28,map_add,map_zsmul,hP] at h
    calc
      _ = P v0 - P v28 := by simp only [v0,v28,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_1_3 : v1 ≠ v3 := by
    intro he
    apply hsep (-2) (0) (by decide)
    have h := congrArg P he
    simp only [v1,v3,map_add,map_zsmul,hP] at h
    calc
      _ = P v1 - P v3 := by simp only [v1,v3,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_1_9 : v1 ≠ v9 := by
    intro he
    apply avoid ⟨0,by decide⟩
    change difference T x = (-1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b)
    have h := congrArg T (sub_eq_zero.mpr he.symm)
    simp only [id,v9,v1,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_1_21 : v1 ≠ v21 := by
    intro he
    apply hsep (1) (-3) (by decide)
    have h := congrArg P he
    simp only [v1,v21,map_add,map_zsmul,hP] at h
    calc
      _ = P v1 - P v21 := by simp only [v1,v21,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_1_27 : v1 ≠ v27 := by
    intro he
    apply hsep (0) (-2) (by decide)
    have h := congrArg P he
    simp only [v1,v27,map_add,map_zsmul,hP] at h
    calc
      _ = P v1 - P v27 := by simp only [v1,v27,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_2_4 : v2 ≠ v4 := by
    intro he
    apply hsep (1) (0) (by decide)
    have h := congrArg P he
    simp only [v2,v4,map_add,map_zsmul,hP] at h
    calc
      _ = P v2 - P v4 := by simp only [v2,v4,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_2_10 : v2 ≠ v10 := by
    intro he
    apply avoid ⟨0,by decide⟩
    change difference T x = (-1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b)
    have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he.symm)
    simp only [id,v10,v2,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_2_16 : v2 ≠ v16 := by
    intro he
    apply avoid ⟨1,by decide⟩
    change difference T x = (-3 : ℤ) • (a) + (-2 : ℤ) • (T a) + (2 : ℤ) • (b) + (2 : ℤ) • (T b)
    have h := congrArg T (sub_eq_zero.mpr he)
    simp only [id,v2,v16,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-3 : ℤ) • (a) + (-2 : ℤ) • (T a) + (2 : ℤ) • (b) + (2 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_2_20 : v2 ≠ v20 := by
    intro he
    apply hsep (-2) (3) (by decide)
    have h := congrArg P he
    simp only [v2,v20,map_add,map_zsmul,hP] at h
    calc
      _ = P v2 - P v20 := by simp only [v2,v20,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_2_26 : v2 ≠ v26 := by
    intro he
    apply hsep (0) (1) (by decide)
    have h := congrArg P he
    simp only [v2,v26,map_add,map_zsmul,hP] at h
    calc
      _ = P v2 - P v26 := by simp only [v2,v26,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_3_15 : v3 ≠ v15 := by
    intro he
    apply avoid ⟨1,by decide⟩
    change difference T x = (-3 : ℤ) • (a) + (-2 : ℤ) • (T a) + (2 : ℤ) • (b) + (2 : ℤ) • (T b)
    have h := congrArg T (sub_eq_zero.mpr he)
    simp only [id,v3,v15,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-3 : ℤ) • (a) + (-2 : ℤ) • (T a) + (2 : ℤ) • (b) + (2 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_4_8 : v4 ≠ v8 := by
    intro he
    apply hsep (0) (-1) (by decide)
    have h := congrArg P he
    simp only [v4,v8,map_add,map_zsmul,hP] at h
    calc
      _ = P v4 - P v8 := by simp only [v4,v8,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_4_14 : v4 ≠ v14 := by
    intro he
    apply avoid ⟨1,by decide⟩
    change difference T x = (-3 : ℤ) • (a) + (-2 : ℤ) • (T a) + (2 : ℤ) • (b) + (2 : ℤ) • (T b)
    have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he)
    simp only [id,v4,v14,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-3 : ℤ) • (a) + (-2 : ℤ) • (T a) + (2 : ℤ) • (b) + (2 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_4_16 : v4 ≠ v16 := by
    intro he
    apply hsep (3) (-2) (by decide)
    have h := congrArg P he
    simp only [v4,v16,map_add,map_zsmul,hP] at h
    calc
      _ = P v4 - P v16 := by simp only [v4,v16,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_4_22 : v4 ≠ v22 := by
    intro he
    apply hsep (2) (-3) (by decide)
    have h := congrArg P he
    simp only [v4,v22,map_add,map_zsmul,hP] at h
    calc
      _ = P v4 - P v22 := by simp only [v4,v22,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_4_28 : v4 ≠ v28 := by
    intro he
    apply avoid ⟨0,by decide⟩
    change difference T x = (-1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b)
    have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he)
    simp only [id,v4,v28,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_5_7 : v5 ≠ v7 := by
    intro he
    apply hsep (0) (-1) (by decide)
    have h := congrArg P he
    simp only [v5,v7,map_add,map_zsmul,hP] at h
    calc
      _ = P v5 - P v7 := by simp only [v5,v7,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_5_13 : v5 ≠ v13 := by
    intro he
    apply avoid ⟨1,by decide⟩
    change difference T x = (-3 : ℤ) • (a) + (-2 : ℤ) • (T a) + (2 : ℤ) • (b) + (2 : ℤ) • (T b)
    have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he)
    simp only [id,v5,v13,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-3 : ℤ) • (a) + (-2 : ℤ) • (T a) + (2 : ℤ) • (b) + (2 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_5_17 : v5 ≠ v17 := by
    intro he
    apply hsep (3) (-2) (by decide)
    have h := congrArg P he
    simp only [v5,v17,map_add,map_zsmul,hP] at h
    calc
      _ = P v5 - P v17 := by simp only [v5,v17,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_5_23 : v5 ≠ v23 := by
    intro he
    apply hsep (2) (-3) (by decide)
    have h := congrArg P he
    simp only [v5,v23,map_add,map_zsmul,hP] at h
    calc
      _ = P v5 - P v23 := by simp only [v5,v23,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_5_29 : v5 ≠ v29 := by
    intro he
    apply avoid ⟨0,by decide⟩
    change difference T x = (-1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b)
    have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he)
    simp only [id,v5,v29,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_5_31 : v5 ≠ v31 := by
    intro he
    apply hsep (1) (0) (by decide)
    have h := congrArg P he
    simp only [v5,v31,map_add,map_zsmul,hP] at h
    calc
      _ = P v5 - P v31 := by simp only [v5,v31,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_6_18 : v6 ≠ v18 := by
    intro he
    apply hsep (3) (-2) (by decide)
    have h := congrArg P he
    simp only [v6,v18,map_add,map_zsmul,hP] at h
    calc
      _ = P v6 - P v18 := by simp only [v6,v18,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_6_30 : v6 ≠ v30 := by
    intro he
    apply avoid ⟨0,by decide⟩
    change difference T x = (-1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b)
    have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he)
    simp only [id,v6,v30,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_7_11 : v7 ≠ v11 := by
    intro he
    apply hsep (-2) (3) (by decide)
    have h := congrArg P he
    simp only [v7,v11,map_add,map_zsmul,hP] at h
    calc
      _ = P v7 - P v11 := by simp only [v7,v11,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_7_17 : v7 ≠ v17 := by
    intro he
    apply hsep (3) (-1) (by decide)
    have h := congrArg P he
    simp only [v7,v17,map_add,map_zsmul,hP] at h
    calc
      _ = P v7 - P v17 := by simp only [v7,v17,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_7_19 : v7 ≠ v19 := by
    intro he
    apply hsep (-3) (4) (by decide)
    have h := congrArg P he
    simp only [v7,v19,map_add,map_zsmul,hP] at h
    calc
      _ = P v7 - P v19 := by simp only [v7,v19,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_7_25 : v7 ≠ v25 := by
    intro he
    apply avoid ⟨0,by decide⟩
    change difference T x = (-1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b)
    have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he.symm)
    simp only [id,v25,v7,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_7_31 : v7 ≠ v31 := by
    intro he
    apply avoid ⟨0,by decide⟩
    change difference T x = (-1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b)
    have h := congrArg T (sub_eq_zero.mpr he)
    simp only [id,v7,v31,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_8_10 : v8 ≠ v10 := by
    intro he
    apply hsep (-2) (3) (by decide)
    have h := congrArg P he
    simp only [v8,v10,map_add,map_zsmul,hP] at h
    calc
      _ = P v8 - P v10 := by simp only [v8,v10,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_8_16 : v8 ≠ v16 := by
    intro he
    apply hsep (3) (-1) (by decide)
    have h := congrArg P he
    simp only [v8,v16,map_add,map_zsmul,hP] at h
    calc
      _ = P v8 - P v16 := by simp only [v8,v16,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_8_20 : v8 ≠ v20 := by
    intro he
    apply hsep (-3) (4) (by decide)
    have h := congrArg P he
    simp only [v8,v20,map_add,map_zsmul,hP] at h
    calc
      _ = P v8 - P v20 := by simp only [v8,v20,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_8_26 : v8 ≠ v26 := by
    intro he
    apply avoid ⟨0,by decide⟩
    change difference T x = (-1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b)
    have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he.symm)
    simp only [id,v26,v8,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_9_15 : v9 ≠ v15 := by
    intro he
    apply hsep (3) (-1) (by decide)
    have h := congrArg P he
    simp only [v9,v15,map_add,map_zsmul,hP] at h
    calc
      _ = P v9 - P v15 := by simp only [v9,v15,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_10_14 : v10 ≠ v14 := by
    intro he
    apply hsep (3) (-4) (by decide)
    have h := congrArg P he
    simp only [v10,v14,map_add,map_zsmul,hP] at h
    calc
      _ = P v10 - P v14 := by simp only [v10,v14,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_10_16 : v10 ≠ v16 := by
    intro he
    apply avoid ⟨2,by decide⟩
    change difference T x = (-2 : ℤ) • (a) + (-3 : ℤ) • (T a) + (1 : ℤ) • (b) + (3 : ℤ) • (T b)
    have h := congrArg id (sub_eq_zero.mpr he.symm)
    simp only [id,v16,v10,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-2 : ℤ) • (a) + (-3 : ℤ) • (T a) + (1 : ℤ) • (b) + (3 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_10_22 : v10 ≠ v22 := by
    intro he
    apply avoid ⟨2,by decide⟩
    change difference T x = (-2 : ℤ) • (a) + (-3 : ℤ) • (T a) + (1 : ℤ) • (b) + (3 : ℤ) • (T b)
    have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he)
    simp only [id,v10,v22,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-2 : ℤ) • (a) + (-3 : ℤ) • (T a) + (1 : ℤ) • (b) + (3 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_10_28 : v10 ≠ v28 := by
    intro he
    apply hsep (3) (-4) (by decide)
    have h := congrArg P he
    simp only [v10,v28,map_add,map_zsmul,hP] at h
    calc
      _ = P v10 - P v28 := by simp only [v10,v28,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_11_13 : v11 ≠ v13 := by
    intro he
    apply hsep (3) (-4) (by decide)
    have h := congrArg P he
    simp only [v11,v13,map_add,map_zsmul,hP] at h
    calc
      _ = P v11 - P v13 := by simp only [v11,v13,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_11_17 : v11 ≠ v17 := by
    intro he
    apply avoid ⟨2,by decide⟩
    change difference T x = (-2 : ℤ) • (a) + (-3 : ℤ) • (T a) + (1 : ℤ) • (b) + (3 : ℤ) • (T b)
    have h := congrArg id (sub_eq_zero.mpr he.symm)
    simp only [id,v17,v11,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-2 : ℤ) • (a) + (-3 : ℤ) • (T a) + (1 : ℤ) • (b) + (3 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_11_23 : v11 ≠ v23 := by
    intro he
    apply avoid ⟨2,by decide⟩
    change difference T x = (-2 : ℤ) • (a) + (-3 : ℤ) • (T a) + (1 : ℤ) • (b) + (3 : ℤ) • (T b)
    have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he)
    simp only [id,v11,v23,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-2 : ℤ) • (a) + (-3 : ℤ) • (T a) + (1 : ℤ) • (b) + (3 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_11_29 : v11 ≠ v29 := by
    intro he
    apply hsep (3) (-4) (by decide)
    have h := congrArg P he
    simp only [v11,v29,map_add,map_zsmul,hP] at h
    calc
      _ = P v11 - P v29 := by simp only [v11,v29,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_11_31 : v11 ≠ v31 := by
    intro he
    apply hsep (3) (-2) (by decide)
    have h := congrArg P he
    simp only [v11,v31,map_add,map_zsmul,hP] at h
    calc
      _ = P v11 - P v31 := by simp only [v11,v31,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_12_18 : v12 ≠ v18 := by
    intro he
    apply avoid ⟨2,by decide⟩
    change difference T x = (-2 : ℤ) • (a) + (-3 : ℤ) • (T a) + (1 : ℤ) • (b) + (3 : ℤ) • (T b)
    have h := congrArg id (sub_eq_zero.mpr he.symm)
    simp only [id,v18,v12,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-2 : ℤ) • (a) + (-3 : ℤ) • (T a) + (1 : ℤ) • (b) + (3 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_12_30 : v12 ≠ v30 := by
    intro he
    apply hsep (3) (-4) (by decide)
    have h := congrArg P he
    simp only [v12,v30,map_add,map_zsmul,hP] at h
    calc
      _ = P v12 - P v30 := by simp only [v12,v30,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_13_17 : v13 ≠ v17 := by
    intro he
    apply hsep (2) (0) (by decide)
    have h := congrArg P he
    simp only [v13,v17,map_add,map_zsmul,hP] at h
    calc
      _ = P v13 - P v17 := by simp only [v13,v17,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_13_19 : v13 ≠ v19 := by
    intro he
    apply avoid ⟨2,by decide⟩
    change difference T x = (-2 : ℤ) • (a) + (-3 : ℤ) • (T a) + (1 : ℤ) • (b) + (3 : ℤ) • (T b)
    have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he.symm)
    simp only [id,v19,v13,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-2 : ℤ) • (a) + (-3 : ℤ) • (T a) + (1 : ℤ) • (b) + (3 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_13_25 : v13 ≠ v25 := by
    intro he
    apply hsep (-2) (3) (by decide)
    have h := congrArg P he
    simp only [v13,v25,map_add,map_zsmul,hP] at h
    calc
      _ = P v13 - P v25 := by simp only [v13,v25,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_13_31 : v13 ≠ v31 := by
    intro he
    apply hsep (0) (2) (by decide)
    have h := congrArg P he
    simp only [v13,v31,map_add,map_zsmul,hP] at h
    calc
      _ = P v13 - P v31 := by simp only [v13,v31,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_14_16 : v14 ≠ v16 := by
    intro he
    apply hsep (2) (0) (by decide)
    have h := congrArg P he
    simp only [v14,v16,map_add,map_zsmul,hP] at h
    calc
      _ = P v14 - P v16 := by simp only [v14,v16,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_14_20 : v14 ≠ v20 := by
    intro he
    apply avoid ⟨2,by decide⟩
    change difference T x = (-2 : ℤ) • (a) + (-3 : ℤ) • (T a) + (1 : ℤ) • (b) + (3 : ℤ) • (T b)
    have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he.symm)
    simp only [id,v20,v14,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-2 : ℤ) • (a) + (-3 : ℤ) • (T a) + (1 : ℤ) • (b) + (3 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_14_26 : v14 ≠ v26 := by
    intro he
    apply hsep (-2) (3) (by decide)
    have h := congrArg P he
    simp only [v14,v26,map_add,map_zsmul,hP] at h
    calc
      _ = P v14 - P v26 := by simp only [v14,v26,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_15_21 : v15 ≠ v21 := by
    intro he
    apply avoid ⟨2,by decide⟩
    change difference T x = (-2 : ℤ) • (a) + (-3 : ℤ) • (T a) + (1 : ℤ) • (b) + (3 : ℤ) • (T b)
    have h := congrArg T (sub_eq_zero.mpr he.symm)
    simp only [id,v21,v15,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-2 : ℤ) • (a) + (-3 : ℤ) • (T a) + (1 : ℤ) • (b) + (3 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_15_27 : v15 ≠ v27 := by
    intro he
    apply hsep (-2) (0) (by decide)
    have h := congrArg P he
    simp only [v15,v27,map_add,map_zsmul,hP] at h
    calc
      _ = P v15 - P v27 := by simp only [v15,v27,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_16_20 : v16 ≠ v20 := by
    intro he
    apply hsep (-6) (5) (by decide)
    have h := congrArg P he
    simp only [v16,v20,map_add,map_zsmul,hP] at h
    calc
      _ = P v16 - P v20 := by simp only [v16,v20,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_16_22 : v16 ≠ v22 := by
    intro he
    apply avoid ⟨2,by decide⟩
    change difference T x = (-2 : ℤ) • (a) + (-3 : ℤ) • (T a) + (1 : ℤ) • (b) + (3 : ℤ) • (T b)
    have h := congrArg T (sub_eq_zero.mpr he.symm)
    simp only [id,v22,v16,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-2 : ℤ) • (a) + (-3 : ℤ) • (T a) + (1 : ℤ) • (b) + (3 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_16_26 : v16 ≠ v26 := by
    intro he
    apply hsep (-4) (3) (by decide)
    have h := congrArg P he
    simp only [v16,v26,map_add,map_zsmul,hP] at h
    calc
      _ = P v16 - P v26 := by simp only [v16,v26,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_16_28 : v16 ≠ v28 := by
    intro he
    apply hsep (-2) (0) (by decide)
    have h := congrArg P he
    simp only [v16,v28,map_add,map_zsmul,hP] at h
    calc
      _ = P v16 - P v28 := by simp only [v16,v28,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_17_19 : v17 ≠ v19 := by
    intro he
    apply hsep (-6) (5) (by decide)
    have h := congrArg P he
    simp only [v17,v19,map_add,map_zsmul,hP] at h
    calc
      _ = P v17 - P v19 := by simp only [v17,v19,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_17_23 : v17 ≠ v23 := by
    intro he
    apply avoid ⟨2,by decide⟩
    change difference T x = (-2 : ℤ) • (a) + (-3 : ℤ) • (T a) + (1 : ℤ) • (b) + (3 : ℤ) • (T b)
    have h := congrArg T (sub_eq_zero.mpr he.symm)
    simp only [id,v23,v17,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-2 : ℤ) • (a) + (-3 : ℤ) • (T a) + (1 : ℤ) • (b) + (3 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_17_25 : v17 ≠ v25 := by
    intro he
    apply hsep (-4) (3) (by decide)
    have h := congrArg P he
    simp only [v17,v25,map_add,map_zsmul,hP] at h
    calc
      _ = P v17 - P v25 := by simp only [v17,v25,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_17_29 : v17 ≠ v29 := by
    intro he
    apply hsep (-2) (0) (by decide)
    have h := congrArg P he
    simp only [v17,v29,map_add,map_zsmul,hP] at h
    calc
      _ = P v17 - P v29 := by simp only [v17,v29,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_18_24 : v18 ≠ v24 := by
    intro he
    apply hsep (-4) (3) (by decide)
    have h := congrArg P he
    simp only [v18,v24,map_add,map_zsmul,hP] at h
    calc
      _ = P v18 - P v24 := by simp only [v18,v24,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_18_30 : v18 ≠ v30 := by
    intro he
    apply hsep (-2) (0) (by decide)
    have h := congrArg P he
    simp only [v18,v30,map_add,map_zsmul,hP] at h
    calc
      _ = P v18 - P v30 := by simp only [v18,v30,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_19_23 : v19 ≠ v23 := by
    intro he
    apply hsep (5) (-6) (by decide)
    have h := congrArg P he
    simp only [v19,v23,map_add,map_zsmul,hP] at h
    calc
      _ = P v19 - P v23 := by simp only [v19,v23,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_19_29 : v19 ≠ v29 := by
    intro he
    apply avoid ⟨3,by decide⟩
    change difference T x = (-2 : ℤ) • (T a) + (-1 : ℤ) • (b) + (2 : ℤ) • (T b)
    have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he)
    simp only [id,v19,v29,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-2 : ℤ) • (T a) + (-1 : ℤ) • (b) + (2 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_19_31 : v19 ≠ v31 := by
    intro he
    apply hsep (4) (-3) (by decide)
    have h := congrArg P he
    simp only [v19,v31,map_add,map_zsmul,hP] at h
    calc
      _ = P v19 - P v31 := by simp only [v19,v31,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_20_22 : v20 ≠ v22 := by
    intro he
    apply hsep (5) (-6) (by decide)
    have h := congrArg P he
    simp only [v20,v22,map_add,map_zsmul,hP] at h
    calc
      _ = P v20 - P v22 := by simp only [v20,v22,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_20_28 : v20 ≠ v28 := by
    intro he
    apply avoid ⟨3,by decide⟩
    change difference T x = (-2 : ℤ) • (T a) + (-1 : ℤ) • (b) + (2 : ℤ) • (T b)
    have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he)
    simp only [id,v20,v28,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-2 : ℤ) • (T a) + (-1 : ℤ) • (b) + (2 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_22_26 : v22 ≠ v26 := by
    intro he
    apply hsep (-3) (4) (by decide)
    have h := congrArg P he
    simp only [v22,v26,map_add,map_zsmul,hP] at h
    calc
      _ = P v22 - P v26 := by simp only [v22,v26,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_23_25 : v23 ≠ v25 := by
    intro he
    apply hsep (-3) (4) (by decide)
    have h := congrArg P he
    simp only [v23,v25,map_add,map_zsmul,hP] at h
    calc
      _ = P v23 - P v25 := by simp only [v23,v25,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_23_31 : v23 ≠ v31 := by
    intro he
    apply hsep (-1) (3) (by decide)
    have h := congrArg P he
    simp only [v23,v31,map_add,map_zsmul,hP] at h
    calc
      _ = P v23 - P v31 := by simp only [v23,v31,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_24_30 : v24 ≠ v30 := by
    intro he
    apply hsep (2) (-3) (by decide)
    have h := congrArg P he
    simp only [v24,v30,map_add,map_zsmul,hP] at h
    calc
      _ = P v24 - P v30 := by simp only [v24,v30,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_25_29 : v25 ≠ v29 := by
    intro he
    apply hsep (2) (-3) (by decide)
    have h := congrArg P he
    simp only [v25,v29,map_add,map_zsmul,hP] at h
    calc
      _ = P v25 - P v29 := by simp only [v25,v29,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_25_31 : v25 ≠ v31 := by
    intro he
    apply avoid ⟨0,by decide⟩
    change difference T x = (-1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b)
    have h := congrArg id (sub_eq_zero.mpr he.symm)
    simp only [id,v31,v25,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
    simp only [ha,hb] at h
    have hh : (-1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b) - difference T x = 0 := by
      simp only [difference]; convert h using 1 <;> abel
    exact (sub_eq_zero.mp hh).symm
  have h_26_28 : v26 ≠ v28 := by
    intro he
    apply hsep (2) (-3) (by decide)
    have h := congrArg P he
    simp only [v26,v28,map_add,map_zsmul,hP] at h
    calc
      _ = P v26 - P v28 := by simp only [v26,v28,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  have h_29_31 : v29 ≠ v31 := by
    intro he
    apply hsep (0) (2) (by decide)
    have h := congrArg P he
    simp only [v29,v31,map_add,map_zsmul,hP] at h
    calc
      _ = P v29 - P v31 := by simp only [v29,v31,map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel
      _ = 0 := sub_eq_zero.mpr (congrArg P he)
  refine ⟨L false v0,[R false v1,L false v2,R false v3,L false v4,R true v5,L true v6,R true v7,L false v8,R false v9,L false v10,R true v11,L true v12,R true v13,L false v14,R false v15,L false v16,R true v17,L true v18,R true v19,L false v20,R false v21,L false v22,R true v23,L true v24,R true v25,L false v26,R false v27,L false v28,R true v29,L true v30,R true v31],rfl,?_,?_⟩
  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,h_0_16,h_1_15,h_2_8,h_2_14,h_2_22,h_2_28,h_3_9,h_3_21,h_3_27,h_4_10,h_4_20,h_4_26,h_5_11,h_5_19,h_5_25,h_6_12,h_6_24,h_7_13,h_7_23,h_7_29,h_8_14,h_8_22,h_8_28,h_9_21,h_9_27,h_10_20,h_10_26,h_11_19,h_11_25,h_12_24,h_13_23,h_13_29,h_14_22,h_14_28,h_17_31,h_19_25,h_20_26,h_21_27,h_22_28,h_23_29,h_0_2,h_0_4,h_0_8,h_0_10,h_0_14,h_0_20,h_0_22,h_0_26,h_0_28,h_1_3,h_1_9,h_1_21,h_1_27,h_2_4,h_2_10,h_2_16,h_2_20,h_2_26,h_3_15,h_4_8,h_4_14,h_4_16,h_4_22,h_4_28,h_5_7,h_5_13,h_5_17,h_5_23,h_5_29,h_5_31,h_6_18,h_6_30,h_7_11,h_7_17,h_7_19,h_7_25,h_7_31,h_8_10,h_8_16,h_8_20,h_8_26,h_9_15,h_10_14,h_10_16,h_10_22,h_10_28,h_11_13,h_11_17,h_11_23,h_11_29,h_11_31,h_12_18,h_12_30,h_13_17,h_13_19,h_13_25,h_13_31,h_14_16,h_14_20,h_14_26,h_15_21,h_15_27,h_16_20,h_16_22,h_16_26,h_16_28,h_17_19,h_17_23,h_17_25,h_17_29,h_18_24,h_18_30,h_19_23,h_19_29,h_19_31,h_20_22,h_20_28,h_22_26,h_23_25,h_23_31,h_24_30,h_25_29,h_25_31,h_26_28,h_29_31,not_false_eq_true,and_true,true_and]
  · rw [← hret]
    exact .step e0 (.step e1 (.step e2 (.step e3 (.step e4 (.step e5 (.step e6 (.step e7 (.step e8 (.step e9 (.step e10 (.step e11 (.step e12 (.step e13 (.step e14 (.step e15 (.step e16 (.step e17 (.step e18 (.step e19 (.step e20 (.step e21 (.step e22 (.step e23 (.step e24 (.step e25 (.step e26 (.step e27 (.step e28 (.step e29 (.step e30 (.edge e31)))))))))))))))))))))))))))))))
#print axioms zero_norm_c32_avoiding_four
end OrderTwoSlit
