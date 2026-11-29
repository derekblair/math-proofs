import LaurentSupport

set_option linter.unusedSimpArgs false
namespace OrderTwoSlit.General
variable {F Q : Type*} [AddCommGroup F] [AddCommGroup Q]
variable (T : F ≃+ F) (a b : F)

def thirdRhs : List F := [(-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)) + (-1 : ℤ) • (T (T (b))),(-1 : ℤ) • (T (T (a))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)),(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b)) + (-1 : ℤ) • (T (T (b))),(-1 : ℤ) • (T.symm (T.symm (T.symm (a)))) + (-1 : ℤ) • (T (T (a))) + (1 : ℤ) • (T.symm (T.symm (T.symm (b)))) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (b))]

theorem third_rhs_rectangle (δ : F) (hδ : T δ=δ)
    (ha : T (T (T a))-a=δ) (hb : T (T (T b))-b=δ) :
    thirdRhs T a b =
      let c := -(b+T b+T (T b))
      [c,c+T (T (b-a)),c+(b-a),c+(b-a)+T (T (b-a))] := by
  have inv3 (z : F) (h : T (T (T z))-z=δ) :
      T.symm (T.symm (T.symm z))=z-δ := by
    apply T.injective
    apply T.injective
    apply T.injective
    simp only [AddEquiv.apply_symm_apply,map_sub,hδ]
    have h' : T (T (T z))=z+δ := by
      calc _ = (T (T (T z))-z)+z := by abel
           _ = _ := by rw [h,add_comm]
    rw [h']; abel
  simp only [thirdRhs,List.cons.injEq,inv3 a ha,inv3 b hb,and_true,map_sub]
  exact ⟨by abel,by abel,by abel,by abel⟩

#print axioms third_rhs_rectangle
end OrderTwoSlit.General
