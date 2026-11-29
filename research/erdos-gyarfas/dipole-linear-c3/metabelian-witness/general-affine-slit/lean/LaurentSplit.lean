import LaurentFilter

namespace OrderTwoSlit.General
variable {F Q : Type*} [AddCommGroup F] [AddCommGroup Q]
variable (T : F ≃+ F) (P : F →+ Q) (a b : F)

noncomputable def nearRows : List (Nat × F) := by
  classical
  exact (if P a = -P b then List.ofFn (fun j : Fin 3 => [(2,(-1 : ℤ) • (T (a)) + (-1 : ℤ) • (b)),(2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))),(2,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T (a)) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b))][j]) else []) ++
    (if P a+P a=P b+P b+P b then [(1,(1 : ℤ) • (T.symm (T.symm (a))) + (1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (T.symm (b))) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b))] else []) ++
    (if P a=P b+P b+P b then [(2,(1 : ℤ) • (T.symm (a)) + (-1 : ℤ) • (T.symm (b)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)))] else [])
noncomputable def farRows : List (Nat × F) := by
  classical
  exact (if P a= -(P b+P b) then List.ofFn (fun j : Fin 2 => [(3,(-1 : ℤ) • (T (T (a))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))),(3,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)) + (-1 : ℤ) • (T (T (b))))][j]) else []) ++
    (if P b= -(P a+P a) then [(3,(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (T (T (a))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)))] else []) ++
    (if P b+P b+P b=0 then [(3,(-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)) + (-1 : ℤ) • (T (T (b))))] else [])

theorem active_split :
    activeLaurentRows T P a b=nearRows T P a b ++ farRows T P a b := by
  classical
  simp only [activeLaurentRows,weightedRows,nearRows,farRows,List.append_assoc]

theorem near_good_gap (r : Nat × F) (h : r ∈ nearRows T P a b) : r.1=1 ∨ r.1=2 := by
  classical
  simp only [nearRows,List.mem_append] at h
  rcases h with (h | h) | h
  · split at h
    · obtain ⟨j,hj⟩ := List.mem_ofFn.mp h
      rw [← hj]
      fin_cases j <;> exact Or.inr rfl
    · exact False.elim (List.not_mem_nil h)
  · split at h
    · rw [List.mem_singleton.mp h]; exact Or.inl rfl
    · exact False.elim (List.not_mem_nil h)
  · split at h
    · rw [List.mem_singleton.mp h]; exact Or.inr rfl
    · exact False.elim (List.not_mem_nil h)

theorem far_good_gap (r : Nat × F) (h : r ∈ farRows T P a b) : r.1=3 := by
  classical
  simp only [farRows,List.mem_append] at h
  rcases h with (h | h) | h
  · split at h
    · obtain ⟨j,hj⟩ := List.mem_ofFn.mp h
      rw [← hj]
      fin_cases j <;> rfl
    · exact False.elim (List.not_mem_nil h)
  · split at h
    · rw [List.mem_singleton.mp h]
    · exact False.elim (List.not_mem_nil h)
  · split at h
    · rw [List.mem_singleton.mp h]
    · exact False.elim (List.not_mem_nil h)

theorem opposite_far_empty (hA : P a= -P b) (hn : P b≠0)
    (r1 : P a≠P b+P b) : farRows T P a b=[] := by
  classical
  have D : P a≠ -(P b+P b) := by
    intro e
    have z := neg_injective (hA.symm.trans e)
    exact hn (add_left_cancel (z.symm.trans (add_zero _).symm))
  have E : P b≠ -(P a+P a) := by
    intro e
    have z : P b=P b+P b := e.trans (by rw [hA]; abel)
    exact hn (add_left_cancel (z.symm.trans (add_zero _).symm))
  have H : P b+P b+P b≠0 := fun h => r1 (hA.trans (eq_neg_of_add_eq_zero_left h).symm)
  simp only [farRows,if_neg D,if_neg E,if_neg H,List.nil_append]

theorem nonopposite_near_short (ha : P a≠0) (A : P a≠ -P b) :
    (nearRows T P a b).length < 2 := by
  classical
  unfold nearRows
  simp only [if_neg A,List.nil_append,List.length_append]
  by_cases B : P a+P a=P b+P b+P b
  · have C : P a≠P b+P b+P b := by
      intro e
      exact ha (add_left_cancel ((B.trans e.symm).trans (add_zero _).symm))
    simp [if_pos B,if_neg C]
  · simp only [if_neg B]
    split <;> simp

theorem unequal_far_short (neq : P a≠P b) (ho3 : P b+P b+P b=0)
    (half : Function.Injective (fun z : Q => z+z)) : (farRows T P a b).length < 3 := by
  classical
  have D : P a≠ -(P b+P b) := by
    intro h
    exact neq (h.trans (eq_neg_of_add_eq_zero_right ho3).symm)
  have E : P b≠ -(P a+P a) := by
    intro h
    have d : (P a+P a+P a)+(P a+P a+P a)=0 := by
      calc
        _ = -(P b+P b+P b) := by simp only [h]; abel
        _ = 0 := by rw [ho3,neg_zero]
    have v3 : P a+P a+P a=0 := half (by simpa using d)
    exact neq ((eq_neg_of_add_eq_zero_right v3).trans h.symm)
  simp only [farRows,if_neg D,if_neg E,if_pos ho3,List.nil_append]
  simp

theorem not_three_far_short (ho3 : P b+P b+P b≠0) :
    (farRows T P a b).length < 3 := by
  classical
  by_cases D : P a= -(P b+P b)
  · have E : P b≠ -(P a+P a) := by
      intro e
      have q : P b = (P b+P b)+(P b+P b) := e.trans (by rw [D]; abel)
      apply ho3
      calc
        _ = (P b+P b+(P b+P b))-P b := by abel
        _ = _ := by rw [← q,sub_self]
    simp only [farRows,if_pos D,if_neg E,if_neg ho3,List.append_nil,List.length_ofFn]
    decide
  · simp only [farRows,if_neg D,if_neg ho3,List.nil_append,List.append_nil]
    split <;> simp

#print axioms active_split
#print axioms opposite_far_empty
#print axioms nonopposite_near_short
#print axioms unequal_far_short
#print axioms not_three_far_short
end OrderTwoSlit.General
