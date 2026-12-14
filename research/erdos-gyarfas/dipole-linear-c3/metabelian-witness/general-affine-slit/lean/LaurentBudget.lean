import LaurentSupport

namespace OrderTwoSlit.General
variable {Q F : Type*} [AddCommGroup Q]

noncomputable def weightedCount (u v : Q) : Nat := by
  classical
  exact (if u= -v then 3 else 0) + (if u+u=v+v+v then 1 else 0) +
    (if u=v+v+v then 1 else 0) + (if u= -(v+v) then 2 else 0) +
    (if v= -(u+u) then 1 else 0) + (if v+v+v=0 then 1 else 0)

theorem weighted_count_le_four (u v : Q) (hu : u≠0) (hv : v≠0)
    (half : Function.Injective (fun z : Q => z+z)) (noRatio : u≠v+v) :
    weightedCount u v ≤ 4 := by
  classical
  have h2 (z : Q) (h : z+z=0) : z=0 := half (by simpa using h)
  have bc : ¬ (u+u=v+v+v ∧ u=v+v+v) := by
    intro ⟨e,f⟩
    exact hu (add_left_cancel ((e.trans f.symm).trans (add_zero u).symm))
  unfold weightedCount
  by_cases A : u= -v
  · have D : u≠ -(v+v) := by
      intro e
      have h := neg_injective (A.symm.trans e)
      exact hv (add_left_cancel ((h.symm).trans (add_zero v).symm))
    have E : v≠ -(u+u) := by
      intro e
      have h : v=v+v := e.trans (by rw [A]; abel)
      exact hv (add_left_cancel ((h.symm).trans (add_zero v).symm))
    have C : u≠v+v+v := by
      intro e
      have h : (v+v)+(v+v)=0 := by
        calc
          _ = (v+v+v)+v := by abel
          _ = u+v := congrArg (·+v) e.symm
          _ = 0 := by rw [A,neg_add_cancel]
      exact hv (h2 v (h2 (v+v) h))
    have H : v+v+v≠0 := fun e => noRatio (A.trans (eq_neg_of_add_eq_zero_left e).symm)
    simp only [if_pos A,if_neg D,if_neg E,if_neg C,if_neg H]
    split <;> decide
  · by_cases H : v+v+v=0
    · have B : u+u≠v+v+v := fun e => hu (h2 u (e.trans H))
      have C : u≠v+v+v := fun e => hu (e.trans H)
      simp only [if_neg A,if_pos H,if_neg B,if_neg C]
      split <;> split <;> decide
    · have de : ¬ (u= -(v+v) ∧ v= -(u+u)) := by
        intro ⟨D,E⟩
        have e : v=(v+v)+(v+v) := E.trans (by rw [D]; abel)
        apply H
        calc
          _ = ((v+v)+(v+v))-v := by abel
          _ = _ := by rw [← e,sub_self]
      simp only [if_neg A,if_neg H]
      by_cases B : u+u=v+v+v
      · have C : u≠v+v+v := fun e => bc ⟨B,e⟩
        simp only [if_pos B,if_neg C]
        by_cases D : u= -(v+v)
        · have E : v≠ -(u+u) := fun e => de ⟨D,e⟩
          simp only [if_pos D,if_neg E]; decide
        · simp only [if_neg D]; split <;> decide
      · simp only [if_neg B]
        by_cases D : u= -(v+v)
        · have E : v≠ -(u+u) := fun e => de ⟨D,e⟩
          simp only [if_pos D,if_neg E]; split <;> decide
        · simp only [if_neg D]; split <;> split <;> decide

noncomputable def weightedRows (u v : Q) (a : Fin 3 → Nat × F)
    (b c : Nat × F) (d : Fin 2 → Nat × F) (e h : Nat × F) : List (Nat × F) := by
  classical
  exact (if u= -v then List.ofFn a else []) ++
    (if u+u=v+v+v then [b] else []) ++ (if u=v+v+v then [c] else []) ++
    (if u= -(v+v) then List.ofFn d else []) ++
    (if v= -(u+u) then [e] else []) ++ (if v+v+v=0 then [h] else [])

theorem weightedRows_length (u v : Q) (a : Fin 3 → Nat × F)
    (b c : Nat × F) (d : Fin 2 → Nat × F) (e h : Nat × F) :
    (weightedRows u v a b c d e h).length=weightedCount u v := by
  classical
  unfold weightedRows weightedCount
  simp only [List.length_append]
  split <;> split <;> split <;> split <;> split <;> split <;> simp [*]

#print axioms weighted_count_le_four
#print axioms weightedRows_length
end OrderTwoSlit.General
