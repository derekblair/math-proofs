import LaurentTape
import LaurentBudget
import Mathlib.Tactic.FinCases

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace OrderTwoSlit.General
open OrderTwoRecover
variable {F Q : Type*} [AddCommGroup F] [AddCommGroup Q]
variable (T : F ≃+ F) (P : F →+ Q) (a b : F)

noncomputable def activeLaurentRows : List (Nat × F) :=
  weightedRows (P a) (P b) (fun j : Fin 3 => [(2,(-1 : ℤ) • (T (a)) + (-1 : ℤ) • (b)),(2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))),(2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b))][j]) (1,(1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) (2,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) (fun j : Fin 2 => [(3,(-1 : ℤ) • (T (T (a))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))),(3,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)) + (-1 : ℤ) • (T (T (b))))][j]) (3,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (T (T (a))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) (3,(-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)) + (-1 : ℤ) • (T (T (b))))

theorem activeLaurent_good_gap (row : Nat × F)
    (h : row ∈ activeLaurentRows T P a b) : row.1=1 ∨ row.1=2 ∨ row.1=3 := by
  classical
  simp only [activeLaurentRows,weightedRows,List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · split at h
    · obtain ⟨j,hj⟩ := List.mem_ofFn.mp h; rw [← hj]; fin_cases j <;> exact Or.inr (Or.inl rfl)
    · exact False.elim (List.not_mem_nil h)
  · split at h
    · have he := List.mem_singleton.mp h; rw [he]; exact Or.inl rfl
    · exact False.elim (List.not_mem_nil h)
  · split at h
    · have he := List.mem_singleton.mp h; rw [he]; exact Or.inr (Or.inl rfl)
    · exact False.elim (List.not_mem_nil h)
  · split at h
    · obtain ⟨j,hj⟩ := List.mem_ofFn.mp h; rw [← hj]; fin_cases j <;> exact Or.inr (Or.inr rfl)
    · exact False.elim (List.not_mem_nil h)
  · split at h
    · have he := List.mem_singleton.mp h; rw [he]; exact Or.inr (Or.inr rfl)
    · exact False.elim (List.not_mem_nil h)
  · split at h
    · have he := List.mem_singleton.mp h; rw [he]; exact Or.inr (Or.inr rfl)
    · exact False.elim (List.not_mem_nil h)

theorem activeLaurent_bound
    (ha : P a≠0) (hb : P b≠0) (half : Function.Injective (fun z : Q => z+z))
    (nr : P a ≠ P b + P b) : (activeLaurentRows T P a b).length < 5 := by
  unfold activeLaurentRows
  rw [weightedRows_length]
  exact Nat.lt_succ_of_le (weighted_count_le_four _ _ ha hb half nr)

set_option maxHeartbeats 0 in
theorem collision_in_active (hP : ∀ x, P (T x)=P x)
    (ha : P a≠0) (hb : P b≠0) (half : Function.Injective (fun z : Q => z+z))
    (nr1 : P a ≠ P b + P b) (nr2 : P b ≠ P a + P a) (x : F)
    (row : Nat × F) (hm : row ∈ laurentRows T a b)
    (he : gapExpr T row.1 x = row.2) : row ∈ activeLaurentRows T P a b := by
  classical
  have hi (z : F) : P (T.symm z)=P z := ((hP (T.symm z)).symm.trans (congrArg P (T.apply_symm_apply z)))
  have hzero : P row.2 = 0 := by
    rw [← he]
    by_cases h1 : row.1=1
    · simp [gapExpr,h1,map_sub,hP]
    · by_cases h2 : row.1=2 <;> simp [gapExpr,h1,h2,map_sub,hP]
  have ha2 : P a+P a ≠ 0 := fun h => ha (half (by simpa using h))
  have hb2 : P b+P b ≠ 0 := fun h => hb (half (by simpa using h))
  simp only [laurentRows,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hh : (0 : ℤ) • P a + (-3 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)) + (-1 : ℤ) • (T (T (b)))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel
        _ = 0 := hzero
    have h : P b+P b+P b=0 := by
      calc
        _ = -((0 : ℤ) • P a + (-3 : ℤ) • P b) := by simp only [zero_zsmul,zero_add] <;> abel
        _ = 0 := by rw [hh,neg_zero]
    simp only [activeLaurentRows,weightedRows,List.mem_append,if_pos h]
    exact Or.inr (List.mem_cons_self)
  · have hh : (1 : ℤ) • P a + (-3 : ℤ) • P b = 0 := by
      calc
        _ = P ((1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel
        _ = 0 := hzero
    have h : P a=P b+P b+P b := by
      apply sub_eq_zero.mp
      calc
        _ = (1 : ℤ) • P a + (-3 : ℤ) • P b := by abel
        _ = 0 := by rw [hh] <;> simp
    simp only [activeLaurentRows,weightedRows,List.mem_append,if_pos h]
    exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_cons_self))))
  · have hh : (0 : ℤ) • P a + (-1 : ℤ) • P b = 0 := by
      calc
        _ = P ((1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (-1 : ℤ) • (T.symm (T.symm (b)))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel
        _ = 0 := hzero
    exfalso; apply hb
    calc
      _ = -((0 : ℤ) • P a + (-1 : ℤ) • P b) := by simp only [zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := by rw [hh] <;> simp
  · have hh : (0 : ℤ) • P a + (-2 : ℤ) • P b = 0 := by
      calc
        _ = P ((1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel
        _ = 0 := hzero
    exfalso; apply hb2
    calc
      _ = -((0 : ℤ) • P a + (-2 : ℤ) • P b) := by simp only [zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := by rw [hh] <;> simp
  · have hh : (-1 : ℤ) • P a + (-2 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (T (T (a))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel
        _ = 0 := hzero
    have h : P a= -(P b+P b) := by
      apply sub_eq_zero.mp
      calc
        _ = -((-1 : ℤ) • P a + (-2 : ℤ) • P b) := by abel
        _ = 0 := by rw [hh] <;> simp
    simp only [activeLaurentRows,weightedRows,List.mem_append,if_pos h]
    exact Or.inl (Or.inl (Or.inr (List.mem_ofFn.mpr ⟨⟨0,by decide⟩,rfl⟩)))
  · have hh : (-1 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (a)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel
        _ = 0 := hzero
    exfalso; apply ha
    calc
      _ = -((-1 : ℤ) • P a + (0 : ℤ) • P b) := by simp only [zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := by rw [hh] <;> simp
  · have hh : (1 : ℤ) • P a + (-2 : ℤ) • P b = 0 := by
      calc
        _ = P ((1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel
        _ = 0 := hzero
    exfalso; apply nr1; apply sub_eq_zero.mp
    calc
      _ = (1 : ℤ) • P a + (-2 : ℤ) • P b := by abel
      _ = 0 := hh
  · have hh : (-1 : ℤ) • P a + (-1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (T (a)) + (-1 : ℤ) • (b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel
        _ = 0 := hzero
    have h : P a = -P b := by
      apply sub_eq_zero.mp
      calc
        _ = -((-1 : ℤ) • P a + (-1 : ℤ) • P b) := by abel
        _ = 0 := by rw [hh] <;> simp
    simp only [activeLaurentRows,weightedRows,List.mem_append,if_pos h]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (List.mem_ofFn.mpr ⟨⟨0,by decide⟩,rfl⟩)))))
  · have hh : (-1 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel
        _ = 0 := hzero
    exfalso; apply ha
    calc
      _ = -((-1 : ℤ) • P a + (0 : ℤ) • P b) := by simp only [zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := by rw [hh] <;> simp
  · have hh : (-1 : ℤ) • P a + (-1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel
        _ = 0 := hzero
    have h : P a = -P b := by
      apply sub_eq_zero.mp
      calc
        _ = -((-1 : ℤ) • P a + (-1 : ℤ) • P b) := by abel
        _ = 0 := by rw [hh] <;> simp
    simp only [activeLaurentRows,weightedRows,List.mem_append,if_pos h]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (List.mem_ofFn.mpr ⟨⟨1,by decide⟩,rfl⟩)))))
  · have hh : (0 : ℤ) • P a + (-1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel
        _ = 0 := hzero
    exfalso; apply hb
    calc
      _ = -((0 : ℤ) • P a + (-1 : ℤ) • P b) := by simp only [zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := by rw [hh] <;> simp
  · have hh : (1 : ℤ) • P a + (-2 : ℤ) • P b = 0 := by
      calc
        _ = P ((1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel
        _ = 0 := hzero
    exfalso; apply nr1; apply sub_eq_zero.mp
    calc
      _ = (1 : ℤ) • P a + (-2 : ℤ) • P b := by abel
      _ = 0 := hh
  · have hh : (-1 : ℤ) • P a + (-2 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)) + (-1 : ℤ) • (T (T (b)))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel
        _ = 0 := hzero
    have h : P a= -(P b+P b) := by
      apply sub_eq_zero.mp
      calc
        _ = -((-1 : ℤ) • P a + (-2 : ℤ) • P b) := by abel
        _ = 0 := by rw [hh] <;> simp
    simp only [activeLaurentRows,weightedRows,List.mem_append,if_pos h]
    exact Or.inl (Or.inl (Or.inr (List.mem_ofFn.mpr ⟨⟨1,by decide⟩,rfl⟩)))
  · have hh : (0 : ℤ) • P a + (-2 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel
        _ = 0 := hzero
    exfalso; apply hb2
    calc
      _ = -((0 : ℤ) • P a + (-2 : ℤ) • P b) := by simp only [zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := by rw [hh] <;> simp
  · have hh : (1 : ℤ) • P a + (-2 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel
        _ = 0 := hzero
    exfalso; apply nr1; apply sub_eq_zero.mp
    calc
      _ = (1 : ℤ) • P a + (-2 : ℤ) • P b := by abel
      _ = 0 := hh
  · have hh : (-2 : ℤ) • P a + (1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b))))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel
        _ = 0 := hzero
    exfalso; apply nr2; apply sub_eq_zero.mp
    calc
      _ = (-2 : ℤ) • P a + (1 : ℤ) • P b := by abel
      _ = 0 := hh
  · have hh : (2 : ℤ) • P a + (-3 : ℤ) • P b = 0 := by
      calc
        _ = P ((1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel
        _ = 0 := hzero
    have h : P a+P a=P b+P b+P b := by
      apply sub_eq_zero.mp
      calc
        _ = (2 : ℤ) • P a + (-3 : ℤ) • P b := by abel
        _ = 0 := by rw [hh] <;> simp
    simp only [activeLaurentRows,weightedRows,List.mem_append,if_pos h]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_cons_self)))))
  · have hh : (-1 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (a))) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (T.symm (b)))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel
        _ = 0 := hzero
    exfalso; apply ha
    calc
      _ = -((-1 : ℤ) • P a + (0 : ℤ) • P b) := by simp only [zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := by rw [hh] <;> simp
  · have hh : (-2 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel
        _ = 0 := hzero
    exfalso; apply ha2
    calc
      _ = -((-2 : ℤ) • P a + (0 : ℤ) • P b) := by simp only [zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := by rw [hh] <;> simp
  · have hh : (-1 : ℤ) • P a + (-1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b)) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel
        _ = 0 := hzero
    have h : P a = -P b := by
      apply sub_eq_zero.mp
      calc
        _ = -((-1 : ℤ) • P a + (-1 : ℤ) • P b) := by abel
        _ = 0 := by rw [hh] <;> simp
    simp only [activeLaurentRows,weightedRows,List.mem_append,if_pos h]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (List.mem_ofFn.mpr ⟨⟨2,by decide⟩,rfl⟩)))))
  · have hh : (-2 : ℤ) • P a + (-1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (T (T (a))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel
        _ = 0 := hzero
    have h : P b= -(P a+P a) := by
      apply sub_eq_zero.mp
      calc
        _ = -((-2 : ℤ) • P a + (-1 : ℤ) • P b) := by abel
        _ = 0 := by rw [hh] <;> simp
    simp only [activeLaurentRows,weightedRows,List.mem_append,if_pos h]
    exact Or.inl (Or.inr (List.mem_cons_self))
  · have hh : (0 : ℤ) • P a + (-1 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel
        _ = 0 := hzero
    exfalso; apply hb
    calc
      _ = -((0 : ℤ) • P a + (-1 : ℤ) • P b) := by simp only [zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := by rw [hh] <;> simp
  · have hh : (-1 : ℤ) • P a + (0 : ℤ) • P b = 0 := by
      calc
        _ = P ((-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel
        _ = 0 := hzero
    exfalso; apply ha
    calc
      _ = -((-1 : ℤ) • P a + (0 : ℤ) • P b) := by simp only [zero_zsmul,zero_add,add_zero] <;> abel
      _ = 0 := by rw [hh] <;> simp
  · have hh : (1 : ℤ) • P a + (-2 : ℤ) • P b = 0 := by
      calc
        _ = P ((1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (a) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b))) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel
        _ = 0 := hzero
    exfalso; apply nr1; apply sub_eq_zero.mp
    calc
      _ = (1 : ℤ) • P a + (-2 : ℤ) • P b := by abel
      _ = 0 := hh

theorem c32_five_third_displacements
    (anti : antiFree T)
    (pa : ∀ y, difference T y ≠ a) (pb : ∀ y, difference T y ≠ b)
    (hmove : T (b-a) ≠ b-a) (hplus : T (T (b-a)) ≠ -(b-a))
    (half : Function.Injective (fun z : F ⧸ (differenceHom T).range => z+z))
    (nr1 : qdiff T a ≠ qdiff T b + qdiff T b)
    (nr2 : qdiff T b ≠ qdiff T a + qdiff T a)
    (start : Fin 5 → F) (hinj : Function.Injective (fun i => gapExpr T 3 (start i))) :
    HasCycle (affine T a) (affine T b) 32 := by
  let P := qdiff T
  have ha := qdiff_nonzero_of_proper T a pa
  have hb := qdiff_nonzero_of_proper T b pb
  obtain ⟨i,hi⟩ := avoid_list_by_third T anti (activeLaurentRows T P a b)
    (activeLaurent_bound T P a b ha hb half nr1) (activeLaurent_good_gap T P a b) start hinj
  apply w32_of_laurent_avoid T a b (start i) anti pa pb hmove hplus
  intro row hr he
  exact hi row (collision_in_active T P a b (invariant_qdiff T) ha hb half nr1 nr2 _ row hr he) he

#print axioms collision_in_active
#print axioms c32_five_third_displacements
end OrderTwoSlit.General
