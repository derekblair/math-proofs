import MathProofs.DyadicRank.MomentLevelAddress

/-! Equality of the ancestor bits forces descent through the
same child at each step. Unequal final bits then identify exactly
the other shore. -/
noncomputable section
namespace DyadicRank.MomentLevel
open Finset
variable {n : ℕ} {vs : List (Fin n)} {x y : Fin n}

theorem halves_union (vs : List (Fin n)) :
    (left vs).toFinset ∪ (right vs).toFinset = vs.toFinset := by
  rw [← List.toFinset_append,join]

theorem opposite_subset (d : ℕ) (vs : List (Fin n)) (x : Fin n) :
    opposite d vs x ⊆ vs.toFinset := by
  induction d generalizing vs with
  | zero =>
    rw [← halves_union vs,opposite]
    split
    · exact subset_union_right
    · exact subset_union_left
  | succ d ih =>
    rw [← halves_union vs,opposite]
    split
    · intro y hy
      exact mem_union.mpr (Or.inl (ih (left vs) hy))
    · intro y hy
      exact mem_union.mpr (Or.inr (ih (right vs) hy))

theorem half_cases (h : vs.Nodup) (hx : x ∈ vs.toFinset) :
    (x ∈ (left vs).toFinset ∧ x ∉ (right vs).toFinset) ∨
    (x ∉ (left vs).toFinset ∧ x ∈ (right vs).toFinset) := by
  have hj := (shores h).2.2
  rw [← halves_union vs,mem_union] at hx
  exact hx.imp (fun e => ⟨e,disjoint_left.mp hj e⟩)
    (fun e => ⟨disjoint_left.mp hj.symm e,e⟩)

theorem across_finset (d : ℕ) (h : vs.Nodup) (hx : x ∈ vs.toFinset) (hy : y ∈ vs.toFinset) :
    across (address d vs x) (address d vs y) = true ↔ y ∈ opposite d vs x := by
  induction d generalizing vs with
  | zero =>
    by_cases hu : x ∈ (left vs).toFinset
    · rcases half_cases h hy with ⟨hk,hr⟩ | ⟨hk,hr⟩
      · simp only [address,opposite,ite_eq_left hu,ite_eq_left hk]
        exact iff_of_false (by decide) hr
      · simp only [address,opposite,ite_eq_left hu,ite_eq_right hk]
        exact iff_of_true rfl hr
    · rcases half_cases h hy with ⟨hk,_⟩ | ⟨hk,_⟩
      · simp only [address,opposite,ite_eq_right hu,ite_eq_left hk]
        exact iff_of_true rfl hk
      · simp only [address,opposite,ite_eq_right hu,ite_eq_right hk]
        exact iff_of_false (by decide) hk
  | succ d ih =>
    obtain ⟨hl,hr,_⟩ := shores h
    rcases half_cases h hx with ⟨hu,_⟩ | ⟨hu,hv⟩
    · rcases half_cases h hy with ⟨hy',_⟩ | ⟨hy',_⟩
      · simp only [address,opposite,ite_eq_left hu,ite_eq_left hy',across_extend]
        exact ih hl hu hy'
      · have hn : y ∉ opposite d (left vs) x := fun e => hy' (opposite_subset _ _ _ e)
        simp only [address,opposite,ite_eq_left hu,ite_eq_right hy']
        exact iff_of_false (by simp [across,extend]) hn
    · rcases half_cases h hy with ⟨hy',hn⟩ | ⟨hy',hz⟩
      · have he : y ∉ opposite d (right vs) x := fun e => hn (opposite_subset _ _ _ e)
        simp only [address,opposite,ite_eq_right hu,ite_eq_left hy']
        exact iff_of_false (by simp [across,extend]) he
      · simp only [address,opposite,ite_eq_right hu,ite_eq_right hy',across_extend]
        exact ih hr hv hz

theorem across_iff (d : ℕ) (h : vs.Nodup) (hx : x ∈ vs) (hy : y ∈ vs) :
    across (address d vs x) (address d vs y) = true ↔ y ∈ opposite d vs x :=
  across_finset d h (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)

end DyadicRank.MomentLevel
