import PSDPartition
open scoped BigOperators
open Finset
namespace StencilPSD
noncomputable def tensorQ {A : Type*} (Q : Matrix A A ℝ) (m : ℕ) :
    Matrix (Fin m→A) (Fin m→A) ℝ :=
  fun p q=>∏ i,Q (p i) (q i)

theorem tensor_psd {A : Type*} [Fintype A] [DecidableEq A]
    (Q : Matrix A A ℝ) (hQ : Q.PosSemidef) (m : ℕ) :
    (tensorQ Q m).PosSemidef := by
  classical
  induction m with
  | zero =>
    have he : tensorQ Q 0=1 := by
      ext x y
      have h : x=y := Subsingleton.elim _ _
      subst y
      simp [tensorQ]
    rw [he]
    exact Matrix.PosSemidef.one
  | succ m ih =>
    have h := hQ.kronecker ih
    have hs := h.submatrix (fun w : Fin (m+1)→A => (w 0,fun i=>w i.succ))
    convert hs using 1
    ext p q
    simp [tensorQ,Matrix.kroneckerMap_apply,Fin.prod_univ_succ]

theorem psd_to_quadratic {A : Type*} [Fintype A]
    (Q : Matrix A A ℝ) (hQ : Q.PosSemidef) (x : A→ℝ) :
    0 ≤ ∑ a : A,∑ b : A,Q a b*x a*x b := by
  have h := hQ.dotProduct_mulVec_nonneg x
  have he : (star x ⬝ᵥ Q.mulVec x)=∑ a : A,∑ b : A,Q a b*x a*x b := by
    simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    ring
  rw [←he]
  exact h

theorem tensor_partition_bound {A T : Type*} [Fintype A] [DecidableEq A]
    [Fintype T] [DecidableEq T] (Q : Matrix A A ℝ) (hQ : Q.PosSemidef) (m : ℕ)
    (f : (Fin m→A)→T) :
    (∑ a : Fin m→A,∑ b : Fin m→A,tensorQ Q m a b) ≤
      (Fintype.card T:ℝ)*(∑ a : Fin m→A,∑ b : Fin m→A,tensorQ Q m a b*ind (f a) (f b)) :=
  partition_bound (tensorQ Q m) (psd_to_quadratic _ (tensor_psd Q hQ m)) f
end StencilPSD
#print axioms StencilPSD.tensor_psd
#print axioms StencilPSD.tensor_partition_bound
