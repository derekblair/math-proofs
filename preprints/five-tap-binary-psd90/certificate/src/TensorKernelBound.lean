import TensorPSD
import TensorFiber
open scoped BigOperators
open Finset
namespace StencilPSD

def pairPi {A : Type*} (m : ℕ) : ((Fin m → A)×(Fin m → A)) ≃ (Fin m → A×A) where
  toFun p i := (p.1 i,p.2 i)
  invFun p := (fun i=>(p i).1,fun i=>(p i).2)
  left_inv := by rintro ⟨p,q⟩; rfl
  right_inv := by intro p; funext i; rfl

theorem tensor_mass {A : Type*} [Fintype A] (Q : Matrix A A ℝ) (m : ℕ) :
    (∑ a : Fin m → A,∑ b : Fin m → A,tensorQ Q m a b)=(∑ a : A,∑ b : A,Q a b)^m := by
  classical
  calc
    _ = ∑ p : (Fin m → A)×(Fin m → A), tensorQ Q m p.1 p.2 := (Fintype.sum_prod_type _).symm
    _ = ∑ p : Fin m → A×A, ∏ i,Q (p i).1 (p i).2 := Fintype.sum_equiv (pairPi m) _ _ (fun p=>rfl)
    _ = ∏ _i : Fin m, ∑ p : A×A,Q p.1 p.2 := (Fintype.prod_sum (fun (_ : Fin m) (p : A×A) => Q p.1 p.2)).symm
    _ = _ := by simp [Fintype.sum_prod_type,Finset.prod_const]

theorem tensor_same_bucket {A T D : Type*} [Fintype A] [Fintype T] [DecidableEq T]
    [Fintype D] [DecidableEq D] (Q : Matrix A A ℝ) (m : ℕ)
    (g : A×A → D) (f : (Fin m → A) → T) (P : (Fin m → D) → Prop) [DecidablePred P]
    (hf : ∀ a b,f a=f b ↔ P (fun i=>g (a i,b i))) :
    (∑ a : Fin m → A,∑ b : Fin m → A,tensorQ Q m a b*ind (f a) (f b)) =
       ∑ d : Fin m → D, if P d then (∏ i,fiberWeight g (fun p=>Q p.1 p.2) (d i)) else 0 := by
  classical
  calc
    _ = ∑ p : (Fin m → A)×(Fin m → A), tensorQ Q m p.1 p.2*ind (f p.1) (f p.2) := (Fintype.sum_prod_type _).symm
    _ = ∑ x : Fin m → A×A, if P (fun i=>g (x i)) then (∏ i,Q (x i).1 (x i).2) else 0 := by
      apply Fintype.sum_equiv (pairPi m)
      intro p
      simp only [tensorQ,ind,mul_ite,mul_one,mul_zero,pairPi,Equiv.coe_fn_mk,hf]
      by_cases h : P (fun i=>g (p.1 i,p.2 i)) <;> simp [h]
    _ = _ := tensor_filter g (fun p=>Q p.1 p.2) m P

theorem tensor_kernel_bound {A T D : Type*} [Fintype A] [DecidableEq A]
    [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D]
    (Q : Matrix A A ℝ) (hQ : Q.PosSemidef) (m : ℕ)
    (g : A×A → D) (f : (Fin m → A) → T) (P : (Fin m → D) → Prop) [DecidablePred P]
    (d0 : D) (hP0 : P (fun _=>d0))
    (hf : ∀ a b,f a=f b ↔ P (fun i=>g (a i,b i)))
    (hsupport : ∀ d, P d  →  (∀ i,fiberWeight g (fun p=>Q p.1 p.2) (d i) ≠ 0)  →  d=(fun _=>d0)) :
    (∑ a : A,∑ b : A,Q a b)^m ≤ (Fintype.card T:ℝ)*(fiberWeight g (fun p=>Q p.1 p.2) d0)^m := by
  classical
  have hb := tensor_partition_bound Q hQ m f
  rw [tensor_mass,tensor_same_bucket Q m g f P hf] at hb
  have he :
      (∑ d : Fin m → D, if P d then (∏ i,fiberWeight g (fun p=>Q p.1 p.2) (d i)) else 0) =
      (fiberWeight g (fun p=>Q p.1 p.2) d0)^m := by
    rw [Fintype.sum_eq_single (fun _ : Fin m=>d0)]
    · rw [ite_eq_left hP0]
      simp [Finset.prod_const]
    · intro d hd
      by_cases h : P d
      · rw [ite_eq_left h]
        by_contra! hn
        exact hd (hsupport d h (fun i=>Finset.prod_ne_zero_iff.mp hn i (mem_univ i)))
      · exact ite_eq_right h
  rwa [he] at hb
end StencilPSD
#print axioms StencilPSD.tensor_mass
#print axioms StencilPSD.tensor_same_bucket
#print axioms StencilPSD.tensor_kernel_bound
