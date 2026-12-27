import FourBlockCollision
open scoped BigOperators
open Finset
namespace StencilPSD
def binaryVal {R : Type*} (a : R→ℤ) (n : ℕ) (w : Fin n→R) : ℤ :=
  ∑ k : Fin n,(2:ℤ)^k.val*a (w k)
def interleave {R : Type*} (m : ℕ) (w : Fin m→R×R) : Fin (m*2)→R := fun k =>
  let p := (finProdFinEquiv : Fin m×Fin 2 ≃ Fin (m*2)).symm k
  if p.2=0 then (w p.1).1 else (w p.1).2
theorem interleave_at {R : Type*} (m : ℕ) (w : Fin m→R×R) (i : Fin m) (j : Fin 2) :
    interleave m w (finProdFinEquiv (i,j)) = if j=0 then (w i).1 else (w i).2 := by
  simp [interleave]
theorem interleave_injective {R : Type*} (m : ℕ) : Function.Injective (interleave (R:=R) m) := by
  intro w z h
  funext i
  apply Prod.ext
  · have h0 := congrFun h (finProdFinEquiv (i,(0:Fin 2)))
    simpa [interleave_at] using h0
  · have h1 := congrFun h (finProdFinEquiv (i,(1:Fin 2)))
    simpa [interleave_at] using h1
theorem binary_block_value {R : Type*} (a : R→ℤ) (m : ℕ) (w : Fin m→R×R) :
    binaryVal a (m*2) (interleave m w)=blockVal a m w := by
  unfold binaryVal blockVal
  rw [← Fintype.sum_equiv (finProdFinEquiv : Fin m×Fin 2 ≃ Fin (m*2))
    (fun p => (2:ℤ)^(finProdFinEquiv p).val*a (interleave m w (finProdFinEquiv p)))
    (fun k => (2:ℤ)^k.val*a (interleave m w k)) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two,interleave_at,interleave_at]
  simp [finProdFinEquiv,show (1:Fin 2) ≠ 0 from by decide,pow_add,pow_mul]
  ring
theorem binary_injective_implies_block {R : Type*} (a : R→ℤ) (m : ℕ)
    (hinj : Function.Injective (binaryVal a (m*2))) : Function.Injective (blockVal a m) := by
  intro w z h
  apply interleave_injective m
  apply hinj
  rwa [binary_block_value,binary_block_value]
end StencilPSD
#print axioms StencilPSD.binary_block_value
#print axioms StencilPSD.binary_injective_implies_block
