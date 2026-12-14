import MathProofs.SchreierDipole.Fixed
import MathProofs.SchreierDipole.Branches

namespace SchreierDipole.Affine

universe u
variable {S F : Type u} [AddCommGroup F] {E : Vertex S → Vertex S → Prop}
  {d : Shape} {v : Values F}

theorem finish (w : Window E d v) (proof : Reject.{u} d [])
    (avoid : ¬Dyadic E → ∀ r ∈ d.targets, proj v (r.val v.f) ≠ 0) : Dyadic E := by
  by_contra h
  exact proof { v := v, π := proj v, inv := invariant v, E := E, w := w, no := h, avoid := avoid h } (by simp [Holds])

theorem line (w : Window E .line v) (proof : Reject.{u} .line [])
    (proper : ∀ i, i < 3 → ∀ a, v.T a + offset v i ≠ a) : Dyadic E := by
  apply finish w proof
  intro _ r hr
  have unit (i : ℕ) (h : i < 3) : proj v (v.f i) ≠ 0 := by
    rw [← proj_offset,ne_eq,zero_iff]
    exact fun ⟨a,e⟩ => proper i h a e
  simp only [Shape.targets,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl <;> simp only [Row.val,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,sub_zero] <;> exact unit _ (by decide)

theorem rise (w : Window E .rise v) (proof : Reject.{u} .rise []) : Dyadic E := by
  apply finish w proof
  intro h r hr
  have unit (i : ℕ) (hi : i < 4) : proj v (v.f i) ≠ 0 := by
    rw [← proj_offset]
    exact fun he => h (square w i hi he)
  have triple (i : ℕ) (hi : i < 2) : proj v (v.f i + v.f (i+2) - v.f (i+1)) ≠ 0 := by
    intro he
    apply h (octagon w i hi _)
    simpa only [map_sub,map_add,proj_offset] using he
  simp only [Shape.targets,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Row.val,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,sub_zero]
  · exact triple 0 (by decide)
  · exact triple 1 (by decide)
  all_goals exact unit _ (by decide)

theorem band (w : Window E .band v) (proof : Reject.{u} .band []) : Dyadic E := by
  apply finish w proof
  intro h r hr
  have pair (i : ℕ) (hi : i < 3) : proj v (v.f i + v.f (i+3)) ≠ 0 := by
    intro he
    apply h (rectangle w i hi _)
    simpa only [map_add,proj_offset] using he
  simp only [Shape.targets,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl <;> simp only [Row.val,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,sub_zero]
  · exact pair 0 (by decide)
  · exact pair 1 (by decide)
  · exact pair 2 (by decide)

end SchreierDipole.Affine
