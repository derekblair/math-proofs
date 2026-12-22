import MathProofs.DyadicRank.WordAdjugate

/-! Singular adjugates from two stopped Gauss–Jordan runs and one cofactor. -/
noncomputable section
namespace DyadicRank.Bits
open Matrix Finset
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

/-- Replacing row j of the identity by a dependence kills row j of the
product. Only column j of its adjugate can survive. -/
theorem adj_relation (A : Matrix I I K) (v : I → K) (hv : v ᵥ* A = 0) (j x y : I) :
    A.adjugate x j * v y = v j * A.adjugate x y := by
  let T := (1 : Matrix I I K).updateRow j v
  have hd : T.det = v j := by
    rw [det_eq_sum_mul_adjugate_row T j]
    have he : ∀ z, T.adjugate z j = (1 : Matrix I I K) z j := by
      intro z
      rw [adjugate_apply, show T = (1 : Matrix I I K).updateRow j v from rfl, updateRow_idem, ← adjugate_apply, adjugate_one]
    simp [he, T, one_apply]
  have h : (T * A).adjugate * T = v j • A.adjugate := by
    rw [adjugate_mul_distrib, Matrix.mul_assoc, adjugate_mul, hd, Matrix.mul_smul, Matrix.mul_one]
  have he := congrArg (fun B : Matrix I I K => B x y) h
  change ((T * A).adjugate * T) x y = _ at he
  rw [Matrix.mul_apply, sum_eq_single j] at he
  · simpa [T, updateRow_mul, adjugate_apply, updateRow_idem] using he
  · intro z _ hz
    apply mul_eq_zero_of_left
    rw [adjugate_apply]
    apply det_eq_zero_of_row_eq_zero j
    intro w
    simp [T, updateRow_mul, hv, updateRow_apply, Ne.symm hz]
  · simp

theorem singular_outer (A : Matrix I I K) (u v : I → K)
    (hu : u ᵥ* Aᵀ = 0) (hv : v ᵥ* A = 0) (i j : I) (hi : u i ≠ 0) (hj : v j ≠ 0)
    (x y : I) :
    A.adjugate i j * (u i)⁻¹ * (v j)⁻¹ * u x * v y = A.adjugate x y := by
  have e := adj_relation Aᵀ u hu i j x
  rw [← adjugate_transpose, transpose_apply, transpose_apply] at e
  field_simp
  linear_combination v y * e + u i * adj_relation A v hv j x y

variable [DecidableEq K]

/-- The number of pending columns locates the failed row in the input order. -/
theorem gj_stops {A : Matrix I I K} (ha : A.det = 0) :
    ∀ (cs rs : List I) (M : Matrix I (I ⊕ I) K) (π : I → I), GJInv A cs rs π M →
    let r := gj cs rs M π
    r.2.2.length ≤ rs.length ∧ ∃ i, rs[rs.length - r.2.2.length]? = some i ∧
      (fun w => r.1 i (.inr w)) ᵥ* A = 0 ∧ ∃ w, r.1 i (.inr w) ≠ 0 := by
  intro cs rs
  induction rs generalizing cs with
  | nil =>
    intro M π inv
    have e := congrArg Matrix.det inv.out
    rw [det_mul, ha, mul_zero, det_one] at e
    exact (zero_ne_one e).elim
  | cons i rs ih =>
    intro M π inv
    simp only [gj]
    cases hf : cs.find? (fun c => decide (M i (.inl c) ≠ 0)) with
    | none =>
      refine ⟨inv.len.le, i, by simp [inv.len], ?_, ?_⟩
      · funext y
        change (∑ w, M i (.inr w) * A w y) = 0
        rw [← inv.prod]
        by_cases hy : y ∈ cs
        · simpa using List.find?_eq_none.mp hf y hy
        · rw [inv.done y hy, ite_eq_right (show i ≠ π y from fun e =>
            inv.fresh y hy (by rw [← e]; exact List.mem_cons_self))]
      · by_contra! h
        exact inv.det (det_eq_zero_of_row_eq_zero i h)
    | some c =>
      have hs := List.find?_some hf
      obtain ⟨hk, w, hw, h⟩ := ih _ _ _ (inv.step (List.mem_of_find?_eq_some hf)
        (of_decide_eq_true hs))
      refine ⟨hk.trans (Nat.le_succ _), w, ?_, h⟩
      generalize (gj (cs.erase c) rs (gjStep (M i (.inl c))⁻¹ i c M) (Function.update π c i)).2.2.length = k at hk hw ⊢
      rw [List.length_cons, show rs.length + 1 - k = rs.length - k + 1 by omega,
        List.getElem?_cons_succ]
      exact hw

end DyadicRank.Bits
