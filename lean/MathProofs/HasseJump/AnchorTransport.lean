import MathProofs.HasseJump.AnchorGenerator

/-! # Transporting labelled oracle replies to the counting query -/

namespace HasseJump.AnchorOrder
open Relation

section
variable {X Y : Type} [Fintype X] [Fintype Y] {R : X → X → Prop} {S : Y → Y → Prop}

private def pull (e : X ≃ Y) (h : ∀ x y, R x y → S (e x) (e y))
    (f : Numberings S) : Numberings R := by
  refine ⟨(e.trans f.val).trans (finCongr (Fintype.card_congr e).symm),?_⟩
  intro x y path
  change (f.val (e x)).val ≤ (f.val (e y)).val
  refine f.property (e x) (e y) ?_
  induction path with
  | refl => exact .refl
  | tail _ a ih => exact ih.tail (h _ _ a)

/-- Transport each numbering by precomposition. The equality of the
cardinalities changes only the bound on positions. -/
def numberingsEquiv (e : X ≃ Y) (h : ∀ x y, R x y ↔ S (e x) (e y)) :
    Numberings R ≃ Numberings S where
  toFun := pull e.symm fun x y a => (h (e.symm x) (e.symm y)).mpr (by simpa using a)
  invFun := pull e fun x y a => (h x y).mp a
  left_inv f := by
    refine Subtype.ext (Equiv.ext fun x => Fin.ext ?_)
    change (f.val (e.symm (e x))).val = (f.val x).val
    rw [e.symm_apply_apply]
  right_inv f := by
    refine Subtype.ext (Equiv.ext fun y => Fin.ext ?_)
    change (f.val (e (e.symm y))).val = (f.val y).val
    rw [e.apply_symm_apply]

end

namespace Family
variable {K m : ℕ} {E : Type} (F : Family K E) (r : E ≃ Fin m) (p T : ℕ)

noncomputable def lifted := build (F.request r p T)

theorem lifted_param : Modulator.forests.param (F.lifted r p T) = 2*K :=
  build_param (F.request r p T)

variable [Fintype E]

theorem lifted_size : (F.lifted r p T).val.1.code.N = 2 * Fintype.card (F.Label p T) :=
  congrArg (2 * ·) (F.label_card r p T).symm

noncomputable def transport (h : F.Forward) :
    Numberings (F.generator p T) ≃ Numberings (edge (F.data r p T)) :=
  numberingsEquiv (F.labels r p T) fun x y => (F.generator_iff r p T h x y).symm

theorem lifted_count (h : F.Forward) :
    Modulator.countTarget (F.lifted r p T) = Nat.card (Numberings (F.generator p T)) :=
  (build_count (F.request r p T)).trans (Nat.card_congr (F.transport r p T h).symm)

theorem independent (h : F.Forward) {n : ℕ} (s : E ≃ Fin n) :
    Modulator.countTarget (F.lifted r p T) = Modulator.countTarget (F.lifted s p T) :=
  (F.lifted_count r p T h).trans (F.lifted_count s p T h).symm

end Family
end HasseJump.AnchorOrder
