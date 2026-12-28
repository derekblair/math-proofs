import MathProofs.DyadicRank.MomentLevelAtlas
import MathProofs.DyadicRank.MomentShoreFormula

/-! Only values of a mask on its own shore matter. At each split
the current sheet gives the same two palettes and tests there. -/
noncomputable section
namespace DyadicRank.MomentLevel
open Finset MomentShore
open Route (Input)
variable {n : ℕ} {I : Type} [DecidableEq I] {N D : Input n}
variable {s t : Finset (Fin n)} {M M' : I → Fin n → Prop}

def EqualOn (s : Finset (Fin n)) (M M' : I → Fin n → Prop) :=
  ∀ i, ∀ x ∈ s, M i x ↔ M' i x

theorem Same.image (h : Same N D s t) :
    (s.image fun x => (D x).toFinset ∩ t) = (s.image fun x => (N x).toFinset ∩ t) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,he⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨x,hx,(h x hx).symm.trans he⟩
  · intro hz
    obtain ⟨x,hx,he⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨x,hx,(h x hx).trans he⟩

theorem Same.slate [Fintype I] (h : Same N D s t) (g : Same N D t s) (B C : Finset I) :
    slates D s t B C = slates N s t B C := by
  let encode := fun U : Finset (Finset (Fin n)) =>
    univ.image fun a : I → ↥U => fun i => if i ∈ B ∪ C then (a i).val else ∅
  refine congrArg encode (show colors D s t B C = colors N s t B C from ?_)
  rw [colors,colors,h.image,g.image]

theorem EqualOn.child_eq (hm : EqualOn s M M') (h : Same N D s t)
    (E : I → I → Prop) (C : Finset I) (u : I → Finset (Fin n)) :
    EqualOn s (child D E M t C u) (child N E M' t C u) := by
  intro i x hx
  simp only [child,tint,h x hx,hm i x hx]

theorem EqualOn.tip_eq (hm : EqualOn s M M') (E : I → I → Prop) (A : Finset I) :
    tip N E s A M = tip N E s A M' := by
  have he (i : I) : eligibleAt N E s M i = eligibleAt N E s M' i := by
    ext x
    by_cases hx : x ∈ s
    · simp only [eligibleAt,mem_filter,hm i x hx]
    · simp [eligibleAt,hx]
  simp only [tip,he]

end DyadicRank.MomentLevel
