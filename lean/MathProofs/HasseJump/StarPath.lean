import MathProofs.HasseJump.StarWidth

/-! # Path bags for star deletion and the three width bounds on codes -/

namespace HasseJump.StarDeletion
open Finset HasseTreedepth

variable {n : ℕ} {G : Fin n → Fin n → Prop} {A : Finset (Fin n)}
    (D : StarDeletion G A)

private def start (x : Fin n) := (D.center x).val * (n+1)

private theorem disjoint {x y : Fin n} (h : D.center x < D.center y) :
    D.start x + n < D.start y := by
  have next := Nat.mul_le_mul_right (n+1) (show (D.center x).val+1 ≤ (D.center y).val from h)
  rw [Nat.succ_mul] at next
  unfold start
  omega

private theorem stop (x : Fin n) : D.start x + n ≤ n * (n+1) := by
  have h := Nat.mul_le_mul_right (n+1) (show (D.center x).val+1 ≤ n from (D.center x).isLt)
  rw [Nat.succ_mul] at h
  unfold start
  omega

private def layout : Intervals (Fin n) (↥A ⊕ Bool) where
  lo x := if x ∈ A then 0 else D.start x + if x = D.center x then 0 else x.val
  hi x := if x ∈ A then n*(n+1) else D.start x + if x = D.center x then n else x.val
  key x := if h : x ∈ A then .inl ⟨x,h⟩ else .inr (decide (x = D.center x))
  nonempty := by
    intro x
    split_ifs <;> omega
  separate := by
    intro x y h k e
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ A
      · rw [dite_eq_left hx,dite_eq_left hy] at e
        exact congrArg Subtype.val (Sum.inl.inj e)
      · simp [hx,hy] at e
    by_cases hy : y ∈ A
    · simp [hx,hy] at e
    rw [dite_eq_right hx,dite_eq_right hy] at e
    rw [ite_eq_right hx,ite_eq_right hy] at h k
    have same : D.center x = D.center y := by
      rcases lt_trichotomy (D.center x) (D.center y) with lt|eq|gt
      · have := D.disjoint lt
        split_ifs at k <;> omega
      · exact eq
      · have := D.disjoint gt
        split_ifs at h <;> omega
    have beginEq : D.start x = D.start y := by rw [start,start,same]
    have bits := Sum.inr.inj e
    by_cases ex : x = D.center x
    · by_cases ey : y = D.center y
      · exact ex.trans (same.trans ey.symm)
      · exact (ey (of_decide_eq_true (bits.symm.trans (decide_eq_true ex)))).elim
    by_cases ey : y = D.center y
    · exact (ex (of_decide_eq_true (bits.trans (decide_eq_true ey)))).elim
    rw [ite_eq_right ex,ite_eq_right ey] at h k
    exact Fin.ext (by omega)

private theorem edge_meets (x y : Fin n) (e : G x y) : D.layout.Meets x y := by
  have sx := D.stop x
  have sy := D.stop y
  change D.layout.lo x ≤ D.layout.hi y ∧ D.layout.lo y ≤ D.layout.hi x
  simp only [layout]
  by_cases hx : x ∈ A
  · rw [ite_eq_left hx,ite_eq_left hx]
    split_ifs <;> omega
  by_cases hy : y ∈ A
  · rw [ite_eq_left hy,ite_eq_left hy]
    split_ifs <;> omega
  rw [ite_eq_right hx,ite_eq_right hx,ite_eq_right hy,ite_eq_right hy]
  obtain ⟨same,a⟩ := D.edge x y hx hy e
  have beginEq : D.start x = D.start y := by rw [start,start,same]
  rcases a with ex | ey
  · rw [ite_eq_left ex,ite_eq_left ex]
    split_ifs <;> omega
  · rw [ite_eq_left ey,ite_eq_left ey]
    split_ifs <;> omega

include D in
theorem path : PathwidthLE G (A.card+1) := by
  apply D.layout.path D.edge_meets
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_bool]

/-- All bounds use the supplied list's *set* of indices. -/
theorem lifted_widths (P : PosetCode) (h : P.IsPoset) {S : Finset (Fin P.N)}
    (T : StarDeletion (HasseAdj P.rel) S) :
    let Q := liftCode P
    Q.td ≤ 2*S.card+4 ∧ treewidth (HasseAdj Q.rel) ≤ 2*S.card+3 ∧
      pathwidth (HasseAdj Q.rel) ≤ 2*S.card+3 := by
  obtain ⟨B,chain⟩ := T.path
  have small : pathwidth (HasseAdj P.rel) ≤ S.card+1 :=
    Nat.sInf_le (s := {w | PathwidthLE (HasseAdj P.rel) w}) ⟨B,chain⟩
  have tree : treewidth (HasseAdj P.rel) ≤ S.card+1 :=
    Nat.sInf_le (s := {w | TreewidthLE (HasseAdj P.rel) w}) ⟨B⟩
  exact ⟨(td_liftCode_le P h T.depth).trans (by omega),
    (tw_liftCode P).trans (by omega),(pw_liftCode P).trans (by omega)⟩

end HasseJump.StarDeletion
