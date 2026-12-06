import CubicNonzeroCount
import CubicMonochrome

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace OrderTwoSlit
open OrderTwoRecover
variable {F Q : Type*} [AddCommGroup F] [AddCommGroup Q]
variable (T : F ≃+ F) (P : F →+ Q) (a b x : F)
variable (hc : ∀ z, cub T z = z)
variable (hP : ∀ z, P (T z) = P z)
variable (hne : T (b-a) ≠ b-a)
variable (hhalf : Function.Injective (fun z : F => z+z))

include x hc hP hne hhalf in
set_option maxHeartbeats 0 in
theorem nonzero_norm_c32_generic
    (nb : b + T b + T (T b) ≠ 0)
    (hpa : P a ≠ 0) (hpb : P b ≠ 0)
    (halfQ : Function.Injective (fun z : Q => z+z))
    (hfa : ∀ z, (affine T a).run z ≠ z)
    (hfb : ∀ z, (affine T b).run z ≠ z)
    (hn : ¬ HasCycle (affine T a) (affine T b) 4)
    (avoid : ∀ y ∈ activeTargets (P a) (P b) (fun j : Fin 3 => [((1 : ℤ) • (T a) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b)),((1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (T b))),((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b)))][j]) (fun j : Fin 3 => [((1 : ℤ) • (T (T a)) + (1 : ℤ) • (T b)),((1 : ℤ) • (T a) + (1 : ℤ) • (T (T b))),((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b))][j]) ((-2 : ℤ) • (a) + (1 : ℤ) • (b)) ((1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b))) ((-1 : ℤ) • (a) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b))), difference T x ≠ y) :
    HasCycle (affine T a) (affine T b) 32 := by
  have h3 (z : F) : T (T (T z)) = z := hc z
  have hd : b-a ≠ 0 := by intro h; apply hne; rw [h,map_zero]
  have hdd : (b-a)+(b-a) ≠ 0 := fun h => hd (hhalf (by simpa using h))
  have hdmin : T (T (b-a)) ≠ b-a := by
    intro h
    apply hne
    exact ((h3 (b-a)).symm.trans (congrArg T h)).symm
  have hdplus : T (T (b-a)) ≠ -(b-a) := by
    intro h
    have h1 : b-a = -(T (b-a)) := (h3 (b-a)).symm.trans ((congrArg T h).trans (map_neg T _))
    have h2 : T (b-a) = -T (T (b-a)) := by
      exact congrArg T h1 |>.trans (map_neg T (T (b-a)))
    have h4 : T (b-a) = b-a := by rw [h2,h,neg_neg]
    exact hne h4
  have hpa2 : P a + P a ≠ 0 := fun h => hpa (halfQ (by simpa using h))
  have hpb2 : P b + P b ≠ 0 := fun h => hpb (halfQ (by simpa using h))
  obtain ⟨ha2,hb2⟩ := gap_two_no_C4 _ _ hfa hfb hn

  let v0 : F := x + (0)
  let v1 : F := x + (0)
  let v2 : F := x + (0)
  let v3 : F := T x + ((1 : ℤ) • (b))
  let v4 : F := T x + ((1 : ℤ) • (b))
  let v5 : F := T (T x) + ((1 : ℤ) • (b) + (1 : ℤ) • (T b))
  let v6 : F := T (T x) + ((1 : ℤ) • (b) + (1 : ℤ) • (T b))
  let v7 : F := x + ((1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b)))
  let v8 : F := x + ((1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b)))
  let v9 : F := x + ((1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b)))
  let v10 : F := T (T x) + ((-1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b)))
  let v11 : F := T (T x) + ((-1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b)))
  let v12 : F := T x + ((-1 : ℤ) • (T a) + (1 : ℤ) • (b) + (1 : ℤ) • (T b))
  let v13 : F := T x + ((-1 : ℤ) • (T a) + (1 : ℤ) • (b) + (1 : ℤ) • (T b))
  let v14 : F := x + ((-1 : ℤ) • (a) + (1 : ℤ) • (b))
  let v15 : F := x + ((-1 : ℤ) • (a) + (1 : ℤ) • (b))
  let v16 : F := x + ((-1 : ℤ) • (a) + (1 : ℤ) • (b))
  let v17 : F := T x + ((1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b))
  let v18 : F := T x + ((1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b))
  let v19 : F := T x + ((1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b))
  let v20 : F := T x + ((1 : ℤ) • (a) + (-1 : ℤ) • (T a) + (1 : ℤ) • (T b))
  let v21 : F := T (T x) + ((1 : ℤ) • (T a) + (-1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (1 : ℤ) • (T (T b)))
  let v22 : F := T (T x) + ((1 : ℤ) • (T a) + (-1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (1 : ℤ) • (T (T b)))
  let v23 : F := x + ((1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (1 : ℤ) • (T b))
  let v24 : F := x + ((1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (1 : ℤ) • (T b))
  let v25 : F := x + ((1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (1 : ℤ) • (T b))
  let v26 : F := T (T x) + ((1 : ℤ) • (T a) + (1 : ℤ) • (b))
  let v27 : F := T (T x) + ((1 : ℤ) • (T a) + (1 : ℤ) • (b))
  let v28 : F := T x + ((1 : ℤ) • (a))
  let v29 : F := T x + ((1 : ℤ) • (a))
  let v30 : F := T x + ((1 : ℤ) • (a))
  let v31 : F := T x + ((1 : ℤ) • (a))
  let v32 : F := x + (0)
  have hret : v32 = v0 := by rfl
  have av0 (h : P a = P b + P b) (j : Fin 3) : difference T x ≠ [((1 : ℤ) • (T a) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b)),((1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (T b))),((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b)))][j] := by
    apply avoid
    simp only [activeTargets,List.mem_append,if_pos h]
    exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_ofFn.mpr ⟨j,rfl⟩))))
  have av1 (h : P a = -P b) (j : Fin 3) : difference T x ≠ [((1 : ℤ) • (T (T a)) + (1 : ℤ) • (T b)),((1 : ℤ) • (T a) + (1 : ℤ) • (T (T b))),((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b))][j] := by
    apply avoid
    simp only [activeTargets,List.mem_append,if_pos h]
    exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_ofFn.mpr ⟨j,rfl⟩))))
  have av2 (h : P b = P a + P a)  : difference T x ≠ (-2 : ℤ) • (a) + (1 : ℤ) • (b) := by
    apply avoid
    simp only [activeTargets,List.mem_append,if_pos h]
    exact Or.inl (Or.inl (Or.inr (List.mem_cons_self)))
  have av3 (h : P a + P a = P b + P b + P b)  : difference T x ≠ (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b)) := by
    apply avoid
    simp only [activeTargets,List.mem_append,if_pos h]
    exact Or.inl (Or.inr (List.mem_cons_self))
  have av4 (h : P a = P b + P b + P b)  : difference T x ≠ (-1 : ℤ) • (a) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b)) := by
    apply avoid
    simp only [activeTargets,List.mem_append,if_pos h]
    exact Or.inr (List.mem_cons_self)
  have e0 : Edge (affine T a) (affine T b) (L false v0) (R true v1) := by
    have h : v1 = v0 := by rfl
    rw [h]
    exact Edge.cross0 v0
  have e1 : Edge (affine T a) (affine T b) (R true v1) (L true v2) := by
    have h : v2 = v1 := by rfl
    rw [h]
    exact Edge.inv (Edge.idEdge _ v1)
  have e2 : Edge (affine T a) (affine T b) (L true v2) (R true v3) := by
    have h : T v2 + b = v3 := by simp only [v2,v3,map_add,map_neg,map_zsmul,map_zero,h3]; abel
    rw [← h]
    exact Edge.marked1 v2
  have e3 : Edge (affine T a) (affine T b) (R true v3) (L true v4) := by
    have h : v4 = v3 := by rfl
    rw [h]
    exact Edge.inv (Edge.idEdge _ v3)
  have e4 : Edge (affine T a) (affine T b) (L true v4) (R true v5) := by
    have h : T v4 + b = v5 := by simp only [v4,v5,map_add,map_neg,map_zsmul,map_zero,h3]; abel
    rw [← h]
    exact Edge.marked1 v4
  have e5 : Edge (affine T a) (affine T b) (R true v5) (L true v6) := by
    have h : v6 = v5 := by rfl
    rw [h]
    exact Edge.inv (Edge.idEdge _ v5)
  have e6 : Edge (affine T a) (affine T b) (L true v6) (R true v7) := by
    have h : T v6 + b = v7 := by simp only [v6,v7,map_add,map_neg,map_zsmul,map_zero,h3]; abel
    rw [← h]
    exact Edge.marked1 v6
  have e7 : Edge (affine T a) (affine T b) (R true v7) (L false v8) := by
    have h : v8 = v7 := by rfl
    rw [h]
    exact Edge.inv (Edge.cross0 v7)
  have e8 : Edge (affine T a) (affine T b) (L false v8) (R false v9) := by
    have h : v9 = v8 := by rfl
    rw [h]
    exact Edge.idEdge _ v8
  have e9 : Edge (affine T a) (affine T b) (R false v9) (L false v10) := by
    have h : T v10 + a = v9 := by simp only [v10,v9,map_add,map_neg,map_zsmul,map_zero,h3]; abel
    rw [← h]
    exact Edge.inv (Edge.marked0 v10)
  have e10 : Edge (affine T a) (affine T b) (L false v10) (R true v11) := by
    have h : v11 = v10 := by rfl
    rw [h]
    exact Edge.cross0 v10
  have e11 : Edge (affine T a) (affine T b) (R true v11) (L true v12) := by
    have h : T v12 + b = v11 := by simp only [v12,v11,map_add,map_neg,map_zsmul,map_zero,h3]; abel
    rw [← h]
    exact Edge.inv (Edge.marked1 v12)
  have e12 : Edge (affine T a) (affine T b) (L true v12) (R true v13) := by
    have h : v13 = v12 := by rfl
    rw [h]
    exact Edge.idEdge _ v12
  have e13 : Edge (affine T a) (affine T b) (R true v13) (L true v14) := by
    have h : T v14 + b = v13 := by simp only [v14,v13,map_add,map_neg,map_zsmul,map_zero,h3]; abel
    rw [← h]
    exact Edge.inv (Edge.marked1 v14)
  have e14 : Edge (affine T a) (affine T b) (L true v14) (R true v15) := by
    have h : v15 = v14 := by rfl
    rw [h]
    exact Edge.idEdge _ v14
  have e15 : Edge (affine T a) (affine T b) (R true v15) (L false v16) := by
    have h : v16 = v15 := by rfl
    rw [h]
    exact Edge.inv (Edge.cross0 v15)
  have e16 : Edge (affine T a) (affine T b) (L false v16) (R false v17) := by
    have h : T v16 + a = v17 := by simp only [v16,v17,map_add,map_neg,map_zsmul,map_zero,h3]; abel
    rw [← h]
    exact Edge.marked0 v16
  have e17 : Edge (affine T a) (affine T b) (R false v17) (L false v18) := by
    have h : v18 = v17 := by rfl
    rw [h]
    exact Edge.inv (Edge.idEdge _ v17)
  have e18 : Edge (affine T a) (affine T b) (L false v18) (R true v19) := by
    have h : v19 = v18 := by rfl
    rw [h]
    exact Edge.cross0 v18
  have e19 : Edge (affine T a) (affine T b) (R true v19) (L true v20) := by
    have h : v20 = v19 := by rfl
    rw [h]
    exact Edge.inv (Edge.idEdge _ v19)
  have e20 : Edge (affine T a) (affine T b) (L true v20) (R true v21) := by
    have h : T v20 + b = v21 := by simp only [v20,v21,map_add,map_neg,map_zsmul,map_zero,h3]; abel
    rw [← h]
    exact Edge.marked1 v20
  have e21 : Edge (affine T a) (affine T b) (R true v21) (L false v22) := by
    have h : v22 = v21 := by rfl
    rw [h]
    exact Edge.inv (Edge.cross0 v21)
  have e22 : Edge (affine T a) (affine T b) (L false v22) (R false v23) := by
    have h : T v22 + a = v23 := by simp only [v22,v23,map_add,map_neg,map_zsmul,map_zero,h3]; abel
    rw [← h]
    exact Edge.marked0 v22
  have e23 : Edge (affine T a) (affine T b) (R false v23) (L false v24) := by
    have h : v24 = v23 := by rfl
    rw [h]
    exact Edge.inv (Edge.idEdge _ v23)
  have e24 : Edge (affine T a) (affine T b) (L false v24) (R true v25) := by
    have h : v25 = v24 := by rfl
    rw [h]
    exact Edge.cross0 v24
  have e25 : Edge (affine T a) (affine T b) (R true v25) (L true v26) := by
    have h : T v26 + b = v25 := by simp only [v26,v25,map_add,map_neg,map_zsmul,map_zero,h3]; abel
    rw [← h]
    exact Edge.inv (Edge.marked1 v26)
  have e26 : Edge (affine T a) (affine T b) (L true v26) (R true v27) := by
    have h : v27 = v26 := by rfl
    rw [h]
    exact Edge.idEdge _ v26
  have e27 : Edge (affine T a) (affine T b) (R true v27) (L true v28) := by
    have h : T v28 + b = v27 := by simp only [v28,v27,map_add,map_neg,map_zsmul,map_zero,h3]; abel
    rw [← h]
    exact Edge.inv (Edge.marked1 v28)
  have e28 : Edge (affine T a) (affine T b) (L true v28) (R true v29) := by
    have h : v29 = v28 := by rfl
    rw [h]
    exact Edge.idEdge _ v28
  have e29 : Edge (affine T a) (affine T b) (R true v29) (L false v30) := by
    have h : v30 = v29 := by rfl
    rw [h]
    exact Edge.inv (Edge.cross0 v29)
  have e30 : Edge (affine T a) (affine T b) (L false v30) (R false v31) := by
    have h : v31 = v30 := by rfl
    rw [h]
    exact Edge.idEdge _ v30
  have e31 : Edge (affine T a) (affine T b) (R false v31) (L false v32) := by
    have h : T v32 + a = v31 := by simp only [v32,v31,map_add,map_neg,map_zsmul,map_zero,h3]; abel
    rw [← h]
    exact Edge.inv (Edge.marked0 v32)
  have h_0_16 : v0 ≠ v16 := by
    intro he
    have hh : (b-a) = 0 := by
      calc
        _ = v16-v0 := by simp only [difference,v0,v16,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact hd (hh)
  have h_1_15 : v1 ≠ v15 := by
    intro he
    have hh : (b-a) = 0 := by
      calc
        _ = v15-v1 := by simp only [difference,v1,v15,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact hd (hh)
  have h_2_14 : v2 ≠ v14 := by
    intro he
    have hh : (b-a) = 0 := by
      calc
        _ = v14-v2 := by simp only [difference,v2,v14,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact hd (hh)
  have h_3_13 : v3 ≠ v13 := by
    intro he
    have hh : T (b-a) = 0 := by
      calc
        _ = v13-v3 := by simp only [difference,v3,v13,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact hd (T.injective (by simpa using hh))
  have h_3_19 : v3 ≠ v19 := by
    intro he
    have hh : T ((b-a) - T (T (b-a))) = 0 := by
      calc
        _ = v19-v3 := by simp only [difference,v3,v19,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact (sub_ne_zero.mpr (Ne.symm hdmin)) (T.injective (by simpa using hh))
  have h_3_29 : v3 ≠ v29 := by
    intro he
    have hh : (b-a) = 0 := by
      calc
        _ = v3-v29 := by simp only [difference,v3,v29,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact hd (hh)
  have h_4_12 : v4 ≠ v12 := by
    intro he
    have hh : T (b-a) = 0 := by
      calc
        _ = v12-v4 := by simp only [difference,v4,v12,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact hd (T.injective (by simpa using hh))
  have h_4_20 : v4 ≠ v20 := by
    intro he
    have hh : T ((b-a) - T (T (b-a))) = 0 := by
      calc
        _ = v20-v4 := by simp only [difference,v4,v20,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact (sub_ne_zero.mpr (Ne.symm hdmin)) (T.injective (by simpa using hh))
  have h_4_28 : v4 ≠ v28 := by
    intro he
    have hh : (b-a) = 0 := by
      calc
        _ = v4-v28 := by simp only [difference,v4,v28,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact hd (hh)
  have h_5_11 : v5 ≠ v11 := by
    intro he
    have hh : T (T (b-a)) = 0 := by
      calc
        _ = v11-v5 := by simp only [difference,v5,v11,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact hd (T.injective (T.injective (by simpa using hh)))
  have h_5_21 : v5 ≠ v21 := by
    intro he
    have hh : T (T ((b-a) - T (T (b-a)))) = 0 := by
      calc
        _ = v21-v5 := by simp only [difference,v5,v21,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact (sub_ne_zero.mpr (Ne.symm hdmin)) (T.injective (T.injective (by simpa using hh)))
  have h_5_27 : v5 ≠ v27 := by
    intro he
    have hh : T (b-a) = 0 := by
      calc
        _ = v5-v27 := by simp only [difference,v5,v27,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact hd (T.injective (by simpa using hh))
  have h_6_26 : v6 ≠ v26 := by
    intro he
    have hh : T (b-a) = 0 := by
      calc
        _ = v6-v26 := by simp only [difference,v6,v26,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact hd (T.injective (by simpa using hh))
  have h_7_25 : v7 ≠ v25 := by
    intro he
    have hh : T (T (b-a)) = 0 := by
      calc
        _ = v7-v25 := by simp only [difference,v7,v25,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact hd (T.injective (T.injective (by simpa using hh)))
  have h_8_24 : v8 ≠ v24 := by
    intro he
    have hh : T (T (b-a)) = 0 := by
      calc
        _ = v8-v24 := by simp only [difference,v8,v24,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact hd (T.injective (T.injective (by simpa using hh)))
  have h_9_23 : v9 ≠ v23 := by
    intro he
    have hh : T (T (b-a)) = 0 := by
      calc
        _ = v9-v23 := by simp only [difference,v9,v23,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact hd (T.injective (T.injective (by simpa using hh)))
  have h_10_22 : v10 ≠ v22 := by
    intro he
    have hh : T (b-a) = 0 := by
      calc
        _ = v10-v22 := by simp only [difference,v10,v22,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact hd (T.injective (by simpa using hh))
  have h_11_21 : v11 ≠ v21 := by
    intro he
    have hh : T (b-a) = 0 := by
      calc
        _ = v11-v21 := by simp only [difference,v11,v21,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact hd (T.injective (by simpa using hh))
  have h_11_27 : v11 ≠ v27 := by
    intro he
    have hh : T (T (T (T (b-a)) + (b-a))) = 0 := by
      calc
        _ = v11-v27 := by simp only [difference,v11,v27,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact (fun z => hdplus (eq_neg_of_add_eq_zero_left z)) (T.injective (T.injective (by simpa using hh)))
  have h_12_20 : v12 ≠ v20 := by
    intro he
    have hh : (b-a) = 0 := by
      calc
        _ = v12-v20 := by simp only [difference,v12,v20,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact hd (hh)
  have h_12_28 : v12 ≠ v28 := by
    intro he
    have hh : T (T (T (b-a)) + (b-a)) = 0 := by
      calc
        _ = v12-v28 := by simp only [difference,v12,v28,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact (fun z => hdplus (eq_neg_of_add_eq_zero_left z)) (T.injective (by simpa using hh))
  have h_13_19 : v13 ≠ v19 := by
    intro he
    have hh : (b-a) = 0 := by
      calc
        _ = v13-v19 := by simp only [difference,v13,v19,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact hd (hh)
  have h_13_29 : v13 ≠ v29 := by
    intro he
    have hh : T (T (T (b-a)) + (b-a)) = 0 := by
      calc
        _ = v13-v29 := by simp only [difference,v13,v29,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact (fun z => hdplus (eq_neg_of_add_eq_zero_left z)) (T.injective (by simpa using hh))
  have h_17_31 : v17 ≠ v31 := by
    intro he
    have hh : T (b-a) = 0 := by
      calc
        _ = v17-v31 := by simp only [difference,v17,v31,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact hd (T.injective (by simpa using hh))
  have h_18_30 : v18 ≠ v30 := by
    intro he
    have hh : T (b-a) = 0 := by
      calc
        _ = v18-v30 := by simp only [difference,v18,v30,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact hd (T.injective (by simpa using hh))
  have h_19_29 : v19 ≠ v29 := by
    intro he
    have hh : T (b-a) = 0 := by
      calc
        _ = v19-v29 := by simp only [difference,v19,v29,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact hd (T.injective (by simpa using hh))
  have h_20_28 : v20 ≠ v28 := by
    intro he
    have hh : T (b-a) = 0 := by
      calc
        _ = v20-v28 := by simp only [difference,v20,v28,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact hd (T.injective (by simpa using hh))
  have h_21_27 : v21 ≠ v27 := by
    intro he
    have hh : T (T (b-a)) = 0 := by
      calc
        _ = v21-v27 := by simp only [difference,v21,v27,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact hd (T.injective (T.injective (by simpa using hh)))
  have h_0_24 : v0 ≠ v24 := by
    intro he
    have hh : T (T (T (b-a)-(b-a))) = 0 := by
      calc
        _ = difference T (v0-v24) := by simp only [difference,v0,v24,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact (sub_ne_zero.mpr hne) (T.injective (T.injective (by simpa using hh)))
  have h_1_25 : v1 ≠ v25 := by
    intro he
    have hh : T (T (T (b-a)-(b-a))) = 0 := by
      calc
        _ = difference T (v1-v25) := by simp only [difference,v1,v25,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact (sub_ne_zero.mpr hne) (T.injective (T.injective (by simpa using hh)))
  have h_7_15 : v7 ≠ v15 := by
    intro he
    have hh : (T (b-a)-(b-a)) = 0 := by
      calc
        _ = difference T (v15-v7) := by simp only [difference,v7,v15,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact (sub_ne_zero.mpr hne) (hh)
  have h_8_16 : v8 ≠ v16 := by
    intro he
    have hh : (T (b-a)-(b-a)) = 0 := by
      calc
        _ = difference T (v16-v8) := by simp only [difference,v8,v16,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact (sub_ne_zero.mpr hne) (hh)
  have h_15_25 : v15 ≠ v25 := by
    intro he
    have hh : T (T (b-a)-(b-a)) = 0 := by
      calc
        _ = difference T (v25-v15) := by simp only [difference,v15,v25,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact (sub_ne_zero.mpr hne) (T.injective (by simpa using hh))
  have h_16_24 : v16 ≠ v24 := by
    intro he
    have hh : T (T (b-a)-(b-a)) = 0 := by
      calc
        _ = difference T (v24-v16) := by simp only [difference,v16,v24,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact (sub_ne_zero.mpr hne) (T.injective (by simpa using hh))
  have h_0_8 : v0 ≠ v8 := by
    intro he
    have hh : (b + T b + T (T b)) = 0 := by
      calc
        _ = v8-v0 := by simp only [difference,v0,v8,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact nb (hh)
  have h_1_7 : v1 ≠ v7 := by
    intro he
    have hh : (b + T b + T (T b)) = 0 := by
      calc
        _ = v7-v1 := by simp only [difference,v1,v7,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
        _ = 0 := by rw [he] <;> simp [difference]
    exact nb (hh)
  have h_1_3 : v1 ≠ v3 := by
    intro he
    apply hfb v1
    calc
      (affine T b).run v1 = v3 := by simp only [affine,v1,v3,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
      _ = v1 := he.symm
  have h_1_5 : v1 ≠ v5 := by
    intro he
    apply hb2 v1
    calc
      (affine T b).run ((affine T b).run v1) = v5 := by simp only [affine,v1,v5,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
      _ = v1 := he.symm
  have h_2_4 : v2 ≠ v4 := by
    intro he
    apply hfb v2
    calc
      (affine T b).run v2 = v4 := by simp only [affine,v2,v4,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
      _ = v2 := he.symm
  have h_2_6 : v2 ≠ v6 := by
    intro he
    apply hb2 v2
    calc
      (affine T b).run ((affine T b).run v2) = v6 := by simp only [affine,v2,v6,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
      _ = v2 := he.symm
  have h_3_5 : v3 ≠ v5 := by
    intro he
    apply hfb v3
    calc
      (affine T b).run v3 = v5 := by simp only [affine,v3,v5,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
      _ = v3 := he.symm
  have h_3_7 : v3 ≠ v7 := by
    intro he
    apply hb2 v3
    calc
      (affine T b).run ((affine T b).run v3) = v7 := by simp only [affine,v3,v7,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
      _ = v3 := he.symm
  have h_4_6 : v4 ≠ v6 := by
    intro he
    apply hfb v4
    calc
      (affine T b).run v4 = v6 := by simp only [affine,v4,v6,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
      _ = v4 := he.symm
  have h_5_7 : v5 ≠ v7 := by
    intro he
    apply hfb v5
    calc
      (affine T b).run v5 = v7 := by simp only [affine,v5,v7,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
      _ = v5 := he.symm
  have h_8_10 : v8 ≠ v10 := by
    intro he
    apply hfa v10
    calc
      (affine T a).run v10 = v8 := by simp only [affine,v8,v10,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
      _ = v10 := he
  have h_11_13 : v11 ≠ v13 := by
    intro he
    apply hfb v13
    calc
      (affine T b).run v13 = v11 := by simp only [affine,v11,v13,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
      _ = v13 := he
  have h_11_15 : v11 ≠ v15 := by
    intro he
    apply hb2 v15
    calc
      (affine T b).run ((affine T b).run v15) = v11 := by simp only [affine,v11,v15,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
      _ = v15 := he
  have h_12_14 : v12 ≠ v14 := by
    intro he
    apply hfb v14
    calc
      (affine T b).run v14 = v12 := by simp only [affine,v12,v14,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
      _ = v14 := he
  have h_13_15 : v13 ≠ v15 := by
    intro he
    apply hfb v15
    calc
      (affine T b).run v15 = v13 := by simp only [affine,v13,v15,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
      _ = v15 := he
  have h_16_18 : v16 ≠ v18 := by
    intro he
    apply hfa v16
    calc
      (affine T a).run v16 = v18 := by simp only [affine,v16,v18,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
      _ = v16 := he.symm
  have h_19_21 : v19 ≠ v21 := by
    intro he
    apply hfb v19
    calc
      (affine T b).run v19 = v21 := by simp only [affine,v19,v21,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
      _ = v19 := he.symm
  have h_22_24 : v22 ≠ v24 := by
    intro he
    apply hfa v22
    calc
      (affine T a).run v22 = v24 := by simp only [affine,v22,v24,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
      _ = v22 := he.symm
  have h_25_27 : v25 ≠ v27 := by
    intro he
    apply hfb v27
    calc
      (affine T b).run v27 = v25 := by simp only [affine,v25,v27,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
      _ = v27 := he
  have h_25_29 : v25 ≠ v29 := by
    intro he
    apply hb2 v29
    calc
      (affine T b).run ((affine T b).run v29) = v25 := by simp only [affine,v25,v29,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
      _ = v29 := he
  have h_26_28 : v26 ≠ v28 := by
    intro he
    apply hfb v28
    calc
      (affine T b).run v28 = v26 := by simp only [affine,v26,v28,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
      _ = v28 := he
  have h_27_29 : v27 ≠ v29 := by
    intro he
    apply hfb v29
    calc
      (affine T b).run v29 = v27 := by simp only [affine,v27,v29,map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel
      _ = v29 := he
  have h_0_10 : v0 ≠ v10 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b)) := by
      have h := congrArg T (sub_eq_zero.mpr he.symm)
      simp only [id,v10,v0,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-1 : ℤ) • P a + (3 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = P b + P b + P b := by
      apply sub_eq_zero.mp
      calc
        _ = -((-1 : ℤ) • P a + (3 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av4 hcond heq
  have h_0_18 : v0 ≠ v18 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (-1 : ℤ) • (T b) := by
      have h := congrArg id (sub_eq_zero.mpr he)
      simp only [id,v0,v18,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (-1 : ℤ) • (T b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (0 : ℤ) • P a + (-1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (-1 : ℤ) • (T b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpb
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_0_22 : v0 ≠ v22 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) := by
      have h := congrArg T (sub_eq_zero.mpr he.symm)
      simp only [id,v22,v0,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (0 : ℤ) • P a + (2 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (1 : ℤ) • (T b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpb2
    have h := hP0
    calc
      _ = ((0 : ℤ) • P a + (2 : ℤ) • P b) := by simp only [zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := by simpa using h
  have h_0_30 : v0 ≠ v30 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) := by
      have h := congrArg id (sub_eq_zero.mpr he)
      simp only [id,v0,v30,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-1 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpa
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_1_11 : v1 ≠ v11 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b)) := by
      have h := congrArg T (sub_eq_zero.mpr he.symm)
      simp only [id,v11,v1,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-1 : ℤ) • P a + (3 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = P b + P b + P b := by
      apply sub_eq_zero.mp
      calc
        _ = -((-1 : ℤ) • P a + (3 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av4 hcond heq
  have h_1_13 : v1 ≠ v13 := by
    intro he
    have heq : difference T x = (1 : ℤ) • (T a) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b) := by
      have h := congrArg id (sub_eq_zero.mpr he)
      simp only [id,v1,v13,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (1 : ℤ) • (T a) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (1 : ℤ) • P a + (-2 : ℤ) • P b = 0 := by
      calc
        _ = P ((1 : ℤ) • (T a) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = P b + P b := by
      apply sub_eq_zero.mp
      calc
        _ = ((1 : ℤ) • P a + (-2 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av0 hcond ⟨0,by decide⟩ heq
  have h_1_19 : v1 ≠ v19 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (-1 : ℤ) • (T b) := by
      have h := congrArg id (sub_eq_zero.mpr he)
      simp only [id,v1,v19,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (-1 : ℤ) • (T b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (0 : ℤ) • P a + (-1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (-1 : ℤ) • (T b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpb
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_1_21 : v1 ≠ v21 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) := by
      have h := congrArg T (sub_eq_zero.mpr he.symm)
      simp only [id,v21,v1,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (0 : ℤ) • P a + (2 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (1 : ℤ) • (T b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpb2
    have h := hP0
    calc
      _ = ((0 : ℤ) • P a + (2 : ℤ) • P b) := by simp only [zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := by simpa using h
  have h_1_27 : v1 ≠ v27 := by
    intro he
    have heq : difference T x = (1 : ℤ) • (T (T a)) + (1 : ℤ) • (T b) := by
      have h := congrArg T (sub_eq_zero.mpr he.symm)
      simp only [id,v27,v1,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (1 : ℤ) • (T (T a)) + (1 : ℤ) • (T b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (1 : ℤ) • P a + (1 : ℤ) • P b = 0 := by
      calc
        _ = P ((1 : ℤ) • (T (T a)) + (1 : ℤ) • (T b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = -P b := by
      apply sub_eq_zero.mp
      calc
        _ = ((1 : ℤ) • P a + (1 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av1 hcond ⟨0,by decide⟩ heq
  have h_1_29 : v1 ≠ v29 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) := by
      have h := congrArg id (sub_eq_zero.mpr he)
      simp only [id,v1,v29,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-1 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpa
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_2_12 : v2 ≠ v12 := by
    intro he
    have heq : difference T x = (1 : ℤ) • (T a) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b) := by
      have h := congrArg id (sub_eq_zero.mpr he)
      simp only [id,v2,v12,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (1 : ℤ) • (T a) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (1 : ℤ) • P a + (-2 : ℤ) • P b = 0 := by
      calc
        _ = P ((1 : ℤ) • (T a) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = P b + P b := by
      apply sub_eq_zero.mp
      calc
        _ = ((1 : ℤ) • P a + (-2 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av0 hcond ⟨0,by decide⟩ heq
  have h_2_20 : v2 ≠ v20 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (-1 : ℤ) • (T b) := by
      have h := congrArg id (sub_eq_zero.mpr he)
      simp only [id,v2,v20,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (-1 : ℤ) • (T b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (0 : ℤ) • P a + (-1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (-1 : ℤ) • (T b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpb
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_2_26 : v2 ≠ v26 := by
    intro he
    have heq : difference T x = (1 : ℤ) • (T (T a)) + (1 : ℤ) • (T b) := by
      have h := congrArg T (sub_eq_zero.mpr he.symm)
      simp only [id,v26,v2,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (1 : ℤ) • (T (T a)) + (1 : ℤ) • (T b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (1 : ℤ) • P a + (1 : ℤ) • P b = 0 := by
      calc
        _ = P ((1 : ℤ) • (T (T a)) + (1 : ℤ) • (T b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = -P b := by
      apply sub_eq_zero.mp
      calc
        _ = ((1 : ℤ) • P a + (1 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av1 hcond ⟨0,by decide⟩ heq
  have h_2_28 : v2 ≠ v28 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) := by
      have h := congrArg id (sub_eq_zero.mpr he)
      simp only [id,v2,v28,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-1 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpa
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_3_11 : v3 ≠ v11 := by
    intro he
    have heq : difference T x = (1 : ℤ) • (T a) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b) := by
      have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he)
      simp only [id,v3,v11,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (1 : ℤ) • (T a) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (1 : ℤ) • P a + (-2 : ℤ) • P b = 0 := by
      calc
        _ = P ((1 : ℤ) • (T a) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = P b + P b := by
      apply sub_eq_zero.mp
      calc
        _ = ((1 : ℤ) • P a + (-2 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av0 hcond ⟨0,by decide⟩ heq
  have h_3_15 : v3 ≠ v15 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) := by
      have h := congrArg id (sub_eq_zero.mpr he.symm)
      simp only [id,v15,v3,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-1 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpa
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_3_21 : v3 ≠ v21 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (-1 : ℤ) • (T b) := by
      have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he)
      simp only [id,v3,v21,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (-1 : ℤ) • (T b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (0 : ℤ) • P a + (-1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (-1 : ℤ) • (T b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpb
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_3_25 : v3 ≠ v25 := by
    intro he
    have heq : difference T x = (1 : ℤ) • (T (T a)) + (1 : ℤ) • (T b) := by
      have h := congrArg id (sub_eq_zero.mpr he.symm)
      simp only [id,v25,v3,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (1 : ℤ) • (T (T a)) + (1 : ℤ) • (T b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (1 : ℤ) • P a + (1 : ℤ) • P b = 0 := by
      calc
        _ = P ((1 : ℤ) • (T (T a)) + (1 : ℤ) • (T b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = -P b := by
      apply sub_eq_zero.mp
      calc
        _ = ((1 : ℤ) • P a + (1 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av1 hcond ⟨0,by decide⟩ heq
  have h_3_27 : v3 ≠ v27 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) := by
      have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he)
      simp only [id,v3,v27,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-1 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpa
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_4_14 : v4 ≠ v14 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) := by
      have h := congrArg id (sub_eq_zero.mpr he.symm)
      simp only [id,v14,v4,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-1 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpa
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_4_26 : v4 ≠ v26 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) := by
      have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he)
      simp only [id,v4,v26,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-1 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpa
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_5_13 : v5 ≠ v13 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) := by
      have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he.symm)
      simp only [id,v13,v5,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-1 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpa
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_5_15 : v5 ≠ v15 := by
    intro he
    have heq : difference T x = (1 : ℤ) • (T a) + (1 : ℤ) • (T (T b)) := by
      have h := congrArg T (sub_eq_zero.mpr he)
      simp only [id,v5,v15,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (1 : ℤ) • (T a) + (1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (1 : ℤ) • P a + (1 : ℤ) • P b = 0 := by
      calc
        _ = P ((1 : ℤ) • (T a) + (1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = -P b := by
      apply sub_eq_zero.mp
      calc
        _ = ((1 : ℤ) • P a + (1 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av1 hcond ⟨1,by decide⟩ heq
  have h_5_19 : v5 ≠ v19 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T (T b)) := by
      have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he.symm)
      simp only [id,v19,v5,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (0 : ℤ) • P a + (-1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpb
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_5_25 : v5 ≠ v25 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) := by
      have h := congrArg T (sub_eq_zero.mpr he)
      simp only [id,v5,v25,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-1 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpa
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_5_29 : v5 ≠ v29 := by
    intro he
    have heq : difference T x = (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (T b)) := by
      have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he.symm)
      simp only [id,v29,v5,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (1 : ℤ) • P a + (-2 : ℤ) • P b = 0 := by
      calc
        _ = P ((1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = P b + P b := by
      apply sub_eq_zero.mp
      calc
        _ = ((1 : ℤ) • P a + (-2 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av0 hcond ⟨1,by decide⟩ heq
  have h_6_12 : v6 ≠ v12 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) := by
      have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he.symm)
      simp only [id,v12,v6,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-1 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpa
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_6_14 : v6 ≠ v14 := by
    intro he
    have heq : difference T x = (1 : ℤ) • (T a) + (1 : ℤ) • (T (T b)) := by
      have h := congrArg T (sub_eq_zero.mpr he)
      simp only [id,v6,v14,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (1 : ℤ) • (T a) + (1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (1 : ℤ) • P a + (1 : ℤ) • P b = 0 := by
      calc
        _ = P ((1 : ℤ) • (T a) + (1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = -P b := by
      apply sub_eq_zero.mp
      calc
        _ = ((1 : ℤ) • P a + (1 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av1 hcond ⟨1,by decide⟩ heq
  have h_6_20 : v6 ≠ v20 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T (T b)) := by
      have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he.symm)
      simp only [id,v20,v6,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (0 : ℤ) • P a + (-1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpb
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_6_28 : v6 ≠ v28 := by
    intro he
    have heq : difference T x = (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (T b)) := by
      have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he.symm)
      simp only [id,v28,v6,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (1 : ℤ) • P a + (-2 : ℤ) • P b = 0 := by
      calc
        _ = P ((1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = P b + P b := by
      apply sub_eq_zero.mp
      calc
        _ = ((1 : ℤ) • P a + (-2 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av0 hcond ⟨1,by decide⟩ heq
  have h_7_11 : v7 ≠ v11 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) := by
      have h := congrArg T (sub_eq_zero.mpr he.symm)
      simp only [id,v11,v7,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-1 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpa
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_7_13 : v7 ≠ v13 := by
    intro he
    have heq : difference T x = (1 : ℤ) • (T a) + (1 : ℤ) • (T (T b)) := by
      have h := congrArg id (sub_eq_zero.mpr he)
      simp only [id,v7,v13,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (1 : ℤ) • (T a) + (1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (1 : ℤ) • P a + (1 : ℤ) • P b = 0 := by
      calc
        _ = P ((1 : ℤ) • (T a) + (1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = -P b := by
      apply sub_eq_zero.mp
      calc
        _ = ((1 : ℤ) • P a + (1 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av1 hcond ⟨1,by decide⟩ heq
  have h_7_19 : v7 ≠ v19 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (b) + (1 : ℤ) • (T (T b)) := by
      have h := congrArg id (sub_eq_zero.mpr he)
      simp only [id,v7,v19,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (b) + (1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (0 : ℤ) • P a + (2 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (b) + (1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpb2
    have h := hP0
    calc
      _ = ((0 : ℤ) • P a + (2 : ℤ) • P b) := by simp only [zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := by simpa using h
  have h_7_21 : v7 ≠ v21 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T (T b)) := by
      have h := congrArg T (sub_eq_zero.mpr he.symm)
      simp only [id,v21,v7,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (0 : ℤ) • P a + (-1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpb
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_7_27 : v7 ≠ v27 := by
    intro he
    have heq : difference T x = (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (T b)) := by
      have h := congrArg T (sub_eq_zero.mpr he.symm)
      simp only [id,v27,v7,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (1 : ℤ) • P a + (-2 : ℤ) • P b = 0 := by
      calc
        _ = P ((1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = P b + P b := by
      apply sub_eq_zero.mp
      calc
        _ = ((1 : ℤ) • P a + (-2 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av0 hcond ⟨1,by decide⟩ heq
  have h_7_29 : v7 ≠ v29 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b)) := by
      have h := congrArg id (sub_eq_zero.mpr he)
      simp only [id,v7,v29,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-1 : ℤ) • P a + (3 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = P b + P b + P b := by
      apply sub_eq_zero.mp
      calc
        _ = -((-1 : ℤ) • P a + (3 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av4 hcond heq
  have h_8_18 : v8 ≠ v18 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (b) + (1 : ℤ) • (T (T b)) := by
      have h := congrArg id (sub_eq_zero.mpr he)
      simp only [id,v8,v18,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (b) + (1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (0 : ℤ) • P a + (2 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (b) + (1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpb2
    have h := hP0
    calc
      _ = ((0 : ℤ) • P a + (2 : ℤ) • P b) := by simp only [zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := by simpa using h
  have h_8_22 : v8 ≠ v22 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T (T b)) := by
      have h := congrArg T (sub_eq_zero.mpr he.symm)
      simp only [id,v22,v8,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (0 : ℤ) • P a + (-1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpb
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_8_30 : v8 ≠ v30 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b)) := by
      have h := congrArg id (sub_eq_zero.mpr he)
      simp only [id,v8,v30,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-1 : ℤ) • P a + (3 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = P b + P b + P b := by
      apply sub_eq_zero.mp
      calc
        _ = -((-1 : ℤ) • P a + (3 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av4 hcond heq
  have h_9_17 : v9 ≠ v17 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (b) + (1 : ℤ) • (T (T b)) := by
      have h := congrArg id (sub_eq_zero.mpr he)
      simp only [id,v9,v17,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (b) + (1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (0 : ℤ) • P a + (2 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (b) + (1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpb2
    have h := hP0
    calc
      _ = ((0 : ℤ) • P a + (2 : ℤ) • P b) := by simp only [zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := by simpa using h
  have h_9_31 : v9 ≠ v31 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b)) := by
      have h := congrArg id (sub_eq_zero.mpr he)
      simp only [id,v9,v31,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-1 : ℤ) • P a + (3 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = P b + P b + P b := by
      apply sub_eq_zero.mp
      calc
        _ = -((-1 : ℤ) • P a + (3 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av4 hcond heq
  have h_10_16 : v10 ≠ v16 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (b) + (1 : ℤ) • (T (T b)) := by
      have h := congrArg T (sub_eq_zero.mpr he)
      simp only [id,v10,v16,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (b) + (1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (0 : ℤ) • P a + (2 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (b) + (1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpb2
    have h := hP0
    calc
      _ = ((0 : ℤ) • P a + (2 : ℤ) • P b) := by simp only [zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := by simpa using h
  have h_10_18 : v10 ≠ v18 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b)) := by
      have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he.symm)
      simp only [id,v18,v10,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (1 : ℤ) • P a + (-2 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = P b + P b := by
      apply sub_eq_zero.mp
      calc
        _ = ((1 : ℤ) • P a + (-2 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av0 hcond ⟨2,by decide⟩ heq
  have h_10_24 : v10 ≠ v24 := by
    intro he
    have heq : difference T x = (-2 : ℤ) • (a) + (1 : ℤ) • (b) := by
      have h := congrArg T (sub_eq_zero.mpr he)
      simp only [id,v10,v24,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-2 : ℤ) • (a) + (1 : ℤ) • (b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-2 : ℤ) • P a + (1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-2 : ℤ) • (a) + (1 : ℤ) • (b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P b = P a + P a := by
      apply sub_eq_zero.mp
      calc
        _ = ((-2 : ℤ) • P a + (1 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av2 hcond heq
  have h_10_30 : v10 ≠ v30 := by
    intro he
    have heq : difference T x = (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b)) := by
      have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he.symm)
      simp only [id,v30,v10,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (2 : ℤ) • P a + (-3 : ℤ) • P b = 0 := by
      calc
        _ = P ((1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a + P a = P b + P b + P b := by
      apply sub_eq_zero.mp
      calc
        _ = ((2 : ℤ) • P a + (-3 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av3 hcond heq
  have h_11_19 : v11 ≠ v19 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b)) := by
      have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he.symm)
      simp only [id,v19,v11,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (1 : ℤ) • P a + (-2 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = P b + P b := by
      apply sub_eq_zero.mp
      calc
        _ = ((1 : ℤ) • P a + (-2 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av0 hcond ⟨2,by decide⟩ heq
  have h_11_25 : v11 ≠ v25 := by
    intro he
    have heq : difference T x = (-2 : ℤ) • (a) + (1 : ℤ) • (b) := by
      have h := congrArg T (sub_eq_zero.mpr he)
      simp only [id,v11,v25,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-2 : ℤ) • (a) + (1 : ℤ) • (b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-2 : ℤ) • P a + (1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-2 : ℤ) • (a) + (1 : ℤ) • (b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P b = P a + P a := by
      apply sub_eq_zero.mp
      calc
        _ = ((-2 : ℤ) • P a + (1 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av2 hcond heq
  have h_11_29 : v11 ≠ v29 := by
    intro he
    have heq : difference T x = (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b)) := by
      have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he.symm)
      simp only [id,v29,v11,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (2 : ℤ) • P a + (-3 : ℤ) • P b = 0 := by
      calc
        _ = P ((1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a + P a = P b + P b + P b := by
      apply sub_eq_zero.mp
      calc
        _ = ((2 : ℤ) • P a + (-3 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av3 hcond heq
  have h_12_26 : v12 ≠ v26 := by
    intro he
    have heq : difference T x = (-2 : ℤ) • (a) + (1 : ℤ) • (b) := by
      have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he)
      simp only [id,v12,v26,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-2 : ℤ) • (a) + (1 : ℤ) • (b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-2 : ℤ) • P a + (1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-2 : ℤ) • (a) + (1 : ℤ) • (b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P b = P a + P a := by
      apply sub_eq_zero.mp
      calc
        _ = ((-2 : ℤ) • P a + (1 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av2 hcond heq
  have h_13_21 : v13 ≠ v21 := by
    intro he
    have heq : difference T x = (-2 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (b) + (-1 : ℤ) • (T b) := by
      have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he)
      simp only [id,v13,v21,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-2 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (b) + (-1 : ℤ) • (T b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-1 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((-2 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (b) + (-1 : ℤ) • (T b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpa
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_13_25 : v13 ≠ v25 := by
    intro he
    have heq : difference T x = (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) := by
      have h := congrArg id (sub_eq_zero.mpr he.symm)
      simp only [id,v25,v13,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (2 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((1 : ℤ) • (T a) + (1 : ℤ) • (T (T a))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpa2
    have h := hP0
    calc
      _ = ((2 : ℤ) • P a + (0 : ℤ) • P b) := by simp only [zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := by simpa using h
  have h_13_27 : v13 ≠ v27 := by
    intro he
    have heq : difference T x = (-2 : ℤ) • (a) + (1 : ℤ) • (b) := by
      have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he)
      simp only [id,v13,v27,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-2 : ℤ) • (a) + (1 : ℤ) • (b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-2 : ℤ) • P a + (1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-2 : ℤ) • (a) + (1 : ℤ) • (b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P b = P a + P a := by
      apply sub_eq_zero.mp
      calc
        _ = ((-2 : ℤ) • P a + (1 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av2 hcond heq
  have h_14_20 : v14 ≠ v20 := by
    intro he
    have heq : difference T x = (-2 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (b) + (-1 : ℤ) • (T b) := by
      have h := congrArg id (sub_eq_zero.mpr he)
      simp only [id,v14,v20,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-2 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (b) + (-1 : ℤ) • (T b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-1 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((-2 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (b) + (-1 : ℤ) • (T b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpa
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_14_26 : v14 ≠ v26 := by
    intro he
    have heq : difference T x = (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) := by
      have h := congrArg T (sub_eq_zero.mpr he.symm)
      simp only [id,v26,v14,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (2 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((1 : ℤ) • (T a) + (1 : ℤ) • (T (T a))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpa2
    have h := hP0
    calc
      _ = ((2 : ℤ) • P a + (0 : ℤ) • P b) := by simp only [zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := by simpa using h
  have h_14_28 : v14 ≠ v28 := by
    intro he
    have heq : difference T x = (-2 : ℤ) • (a) + (1 : ℤ) • (b) := by
      have h := congrArg id (sub_eq_zero.mpr he)
      simp only [id,v14,v28,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-2 : ℤ) • (a) + (1 : ℤ) • (b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-2 : ℤ) • P a + (1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-2 : ℤ) • (a) + (1 : ℤ) • (b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P b = P a + P a := by
      apply sub_eq_zero.mp
      calc
        _ = ((-2 : ℤ) • P a + (1 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av2 hcond heq
  have h_15_19 : v15 ≠ v19 := by
    intro he
    have heq : difference T x = (-2 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (b) + (-1 : ℤ) • (T b) := by
      have h := congrArg id (sub_eq_zero.mpr he)
      simp only [id,v15,v19,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-2 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (b) + (-1 : ℤ) • (T b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-1 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((-2 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (b) + (-1 : ℤ) • (T b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpa
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_15_21 : v15 ≠ v21 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) := by
      have h := congrArg T (sub_eq_zero.mpr he.symm)
      simp only [id,v21,v15,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (1 : ℤ) • P a + (1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = -P b := by
      apply sub_eq_zero.mp
      calc
        _ = ((1 : ℤ) • P a + (1 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av1 hcond ⟨2,by decide⟩ heq
  have h_15_27 : v15 ≠ v27 := by
    intro he
    have heq : difference T x = (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) := by
      have h := congrArg T (sub_eq_zero.mpr he.symm)
      simp only [id,v27,v15,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (2 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((1 : ℤ) • (T a) + (1 : ℤ) • (T (T a))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpa2
    have h := hP0
    calc
      _ = ((2 : ℤ) • P a + (0 : ℤ) • P b) := by simp only [zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := by simpa using h
  have h_15_29 : v15 ≠ v29 := by
    intro he
    have heq : difference T x = (-2 : ℤ) • (a) + (1 : ℤ) • (b) := by
      have h := congrArg id (sub_eq_zero.mpr he)
      simp only [id,v15,v29,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-2 : ℤ) • (a) + (1 : ℤ) • (b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-2 : ℤ) • P a + (1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-2 : ℤ) • (a) + (1 : ℤ) • (b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P b = P a + P a := by
      apply sub_eq_zero.mp
      calc
        _ = ((-2 : ℤ) • P a + (1 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av2 hcond heq
  have h_16_22 : v16 ≠ v22 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) := by
      have h := congrArg T (sub_eq_zero.mpr he.symm)
      simp only [id,v22,v16,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (1 : ℤ) • P a + (1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = -P b := by
      apply sub_eq_zero.mp
      calc
        _ = ((1 : ℤ) • P a + (1 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av1 hcond ⟨2,by decide⟩ heq
  have h_16_30 : v16 ≠ v30 := by
    intro he
    have heq : difference T x = (-2 : ℤ) • (a) + (1 : ℤ) • (b) := by
      have h := congrArg id (sub_eq_zero.mpr he)
      simp only [id,v16,v30,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-2 : ℤ) • (a) + (1 : ℤ) • (b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-2 : ℤ) • P a + (1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-2 : ℤ) • (a) + (1 : ℤ) • (b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P b = P a + P a := by
      apply sub_eq_zero.mp
      calc
        _ = ((-2 : ℤ) • P a + (1 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av2 hcond heq
  have h_17_23 : v17 ≠ v23 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) := by
      have h := congrArg id (sub_eq_zero.mpr he.symm)
      simp only [id,v23,v17,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (1 : ℤ) • P a + (1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = -P b := by
      apply sub_eq_zero.mp
      calc
        _ = ((1 : ℤ) • P a + (1 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av1 hcond ⟨2,by decide⟩ heq
  have h_18_22 : v18 ≠ v22 := by
    intro he
    have heq : difference T x = (-2 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b)) := by
      have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he)
      simp only [id,v18,v22,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-2 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (0 : ℤ) • P a + (-1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-2 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpb
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_18_24 : v18 ≠ v24 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) := by
      have h := congrArg id (sub_eq_zero.mpr he.symm)
      simp only [id,v24,v18,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (1 : ℤ) • P a + (1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = -P b := by
      apply sub_eq_zero.mp
      calc
        _ = ((1 : ℤ) • P a + (1 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av1 hcond ⟨2,by decide⟩ heq
  have h_19_25 : v19 ≠ v25 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) := by
      have h := congrArg id (sub_eq_zero.mpr he.symm)
      simp only [id,v25,v19,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (1 : ℤ) • P a + (1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = -P b := by
      apply sub_eq_zero.mp
      calc
        _ = ((1 : ℤ) • P a + (1 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av1 hcond ⟨2,by decide⟩ heq
  have h_19_27 : v19 ≠ v27 := by
    intro he
    have heq : difference T x = (-2 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (-1 : ℤ) • (T (T b)) := by
      have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he)
      simp only [id,v19,v27,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-2 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (-1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-1 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((-2 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (-1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpa
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_20_26 : v20 ≠ v26 := by
    intro he
    have heq : difference T x = (-2 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (-1 : ℤ) • (T (T b)) := by
      have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he)
      simp only [id,v20,v26,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-2 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (-1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-1 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((-2 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (-1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpa
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_21_25 : v21 ≠ v25 := by
    intro he
    have heq : difference T x = (-2 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (-1 : ℤ) • (T (T b)) := by
      have h := congrArg T (sub_eq_zero.mpr he)
      simp only [id,v21,v25,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-2 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (-1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (-1 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((-2 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (-1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpa
    have h := congrArg Neg.neg hP0
    simpa using h
  have h_21_29 : v21 ≠ v29 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b)) := by
      have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he.symm)
      simp only [id,v29,v21,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (1 : ℤ) • P a + (-2 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = P b + P b := by
      apply sub_eq_zero.mp
      calc
        _ = ((1 : ℤ) • P a + (-2 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av0 hcond ⟨2,by decide⟩ heq
  have h_22_30 : v22 ≠ v30 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b)) := by
      have h := congrArg (fun z => T (T z)) (sub_eq_zero.mpr he.symm)
      simp only [id,v30,v22,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b)) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (1 : ℤ) • P a + (-2 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    have hcond : P a = P b + P b := by
      apply sub_eq_zero.mp
      calc
        _ = ((1 : ℤ) • P a + (-2 : ℤ) • P b) := by abel
        _ = 0 := by rw [hP0] <;> simp
    exact av0 hcond ⟨2,by decide⟩ heq
  have h_23_31 : v23 ≠ v31 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) := by
      have h := congrArg id (sub_eq_zero.mpr he)
      simp only [id,v23,v31,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (0 : ℤ) • P a + (2 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (1 : ℤ) • (T b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpb2
    have h := hP0
    calc
      _ = ((0 : ℤ) • P a + (2 : ℤ) • P b) := by simp only [zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := by simpa using h
  have h_24_30 : v24 ≠ v30 := by
    intro he
    have heq : difference T x = (-1 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) := by
      have h := congrArg id (sub_eq_zero.mpr he)
      simp only [id,v24,v30,map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h
      have h0 : (-1 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel
      exact (sub_eq_zero.mp h0).symm
    have hP0 : (0 : ℤ) • P a + (2 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b) + (1 : ℤ) • (T b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel
        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]
    apply hpb2
    have h := hP0
    calc
      _ = ((0 : ℤ) • P a + (2 : ℤ) • P b) := by simp only [zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := by simpa using h
  refine ⟨L false v0,[R true v1,L true v2,R true v3,L true v4,R true v5,L true v6,R true v7,L false v8,R false v9,L false v10,R true v11,L true v12,R true v13,L true v14,R true v15,L false v16,R false v17,L false v18,R true v19,L true v20,R true v21,L false v22,R false v23,L false v24,R true v25,L true v26,R true v27,L true v28,R true v29,L false v30,R false v31],rfl,?_,?_⟩
  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,h_0_16,h_1_15,h_2_14,h_3_13,h_3_19,h_3_29,h_4_12,h_4_20,h_4_28,h_5_11,h_5_21,h_5_27,h_6_26,h_7_25,h_8_24,h_9_23,h_10_22,h_11_21,h_11_27,h_12_20,h_12_28,h_13_19,h_13_29,h_17_31,h_18_30,h_19_29,h_20_28,h_21_27,h_0_24,h_1_25,h_7_15,h_8_16,h_15_25,h_16_24,h_0_8,h_1_7,h_1_3,h_1_5,h_2_4,h_2_6,h_3_5,h_3_7,h_4_6,h_5_7,h_8_10,h_11_13,h_11_15,h_12_14,h_13_15,h_16_18,h_19_21,h_22_24,h_25_27,h_25_29,h_26_28,h_27_29,h_0_10,h_0_18,h_0_22,h_0_30,h_1_11,h_1_13,h_1_19,h_1_21,h_1_27,h_1_29,h_2_12,h_2_20,h_2_26,h_2_28,h_3_11,h_3_15,h_3_21,h_3_25,h_3_27,h_4_14,h_4_26,h_5_13,h_5_15,h_5_19,h_5_25,h_5_29,h_6_12,h_6_14,h_6_20,h_6_28,h_7_11,h_7_13,h_7_19,h_7_21,h_7_27,h_7_29,h_8_18,h_8_22,h_8_30,h_9_17,h_9_31,h_10_16,h_10_18,h_10_24,h_10_30,h_11_19,h_11_25,h_11_29,h_12_26,h_13_21,h_13_25,h_13_27,h_14_20,h_14_26,h_14_28,h_15_19,h_15_21,h_15_27,h_15_29,h_16_22,h_16_30,h_17_23,h_18_22,h_18_24,h_19_25,h_19_27,h_20_26,h_21_25,h_21_29,h_22_30,h_23_31,h_24_30]
  · rw [← hret]
    exact .step e0 (.step e1 (.step e2 (.step e3 (.step e4 (.step e5 (.step e6 (.step e7 (.step e8 (.step e9 (.step e10 (.step e11 (.step e12 (.step e13 (.step e14 (.step e15 (.step e16 (.step e17 (.step e18 (.step e19 (.step e20 (.step e21 (.step e22 (.step e23 (.step e24 (.step e25 (.step e26 (.step e27 (.step e28 (.step e29 (.step e30 (.edge e31)))))))))))))))))))))))))))))))
#print axioms nonzero_norm_c32_generic
end OrderTwoSlit
