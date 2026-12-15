namespace EGRotation
open Equiv.Perm
variable {D : Type*} [Fintype D] [DecidableEq D]

def faceOf (p : Equiv.Perm D) (x : D) : Face p :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid p) x

theorem faceOf_step (p : Equiv.Perm D) (x : D) : faceOf p (p x)=faceOf p x := by
  apply Quotient.sound
  simpa only [pow_one] using (sameCycle_pow_left (f:=p) (n:=1) (x:=x) (y:=x)).mpr SameCycle.rfl

theorem faceOf_back (p : Equiv.Perm D) (x : D) : faceOf p (p.symm x)=faceOf p x := by
  simpa using (faceOf_step p (p.symm x)).symm

noncomputable def chosen (p j : Equiv.Perm D) (x : D) : Prop :=
  Fintype.equivFin (Face p) (faceOf p x) < Fintype.equivFin (Face p) (faceOf p (j x))

theorem chosen_step (p j : Equiv.Perm D) (flip : ∀ x, j (p x)=p.symm (j x)) (x : D) :
    chosen p j (p x) ↔ chosen p j x := by
  unfold chosen
  rw [flip,faceOf_step,faceOf_back]

theorem chosen_reverse (p j : Equiv.Perm D) (j2 : Function.Involutive j)
    (sep : ∀ x, ¬p.SameCycle x (j x)) (x : D) :
    chosen p j (j x) ↔ ¬ chosen p j x := by
  unfold chosen
  rw [j2 x]
  have hh : faceOf p x ≠ faceOf p (j x) :=
    fun h => sep x (Quotient.exact h)
  have iNe := (Fintype.equivFin (Face p)).injective.ne hh
  omega

noncomputable def restricted (p j : Equiv.Perm D)
    (flip : ∀ x, j (p x)=p.symm (j x)) : Equiv.Perm {x // chosen p j x} :=
  p.subtypePerm (fun x => chosen_step p j flip x)

#print axioms chosen_reverse
#print axioms restricted
end EGRotation
