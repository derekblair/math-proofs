namespace EGRotation
open Equiv Equiv.Perm
variable {D : Type*}

theorem reflection_not_same_face [Finite D] (p j : Equiv.Perm D)
    (flip : ∀ x, j (p x)=p.symm (j x))
    (noPoint : ∀ x, j x≠x) (noEdge : ∀ x, j x≠p x) :
    ∀ x, ¬ p.SameCycle x (j x) := by
  intro x hx
  have semi : SemiconjBy j p p⁻¹ := by
    ext a
    exact flip a
  obtain ⟨n, hn⟩ := hx.exists_nat_pow_eq
  let k := n/2
  let y := (p^k) x
  have hp : j y = ((p⁻¹)^k * p^n) x := by
    have h := congrArg (fun e : Equiv.Perm D => e x) (semi.pow_right k)
    change j ((p^k) x)=((p⁻¹)^k) (j x) at h
    rw [h,← hn,Equiv.Perm.mul_apply]
  have elim : (p⁻¹)^k * p^k = 1 := by
    rw [inv_pow,inv_mul_cancel]
  have cases : n=k+k ∨ n=k+k+1 := by dsimp [k]; omega
  rcases cases with h|h
  · apply noPoint y
    rw [hp,h,pow_add,← mul_assoc,elim,one_mul]
  · apply noEdge y
    rw [hp,h,pow_add p (k+k),pow_add p k k,← mul_assoc,← mul_assoc,elim,one_mul]
    rw [← pow_add, Nat.add_comm k 1,pow_add,pow_one,Equiv.Perm.mul_apply]
 
#print axioms reflection_not_same_face
end EGRotation
