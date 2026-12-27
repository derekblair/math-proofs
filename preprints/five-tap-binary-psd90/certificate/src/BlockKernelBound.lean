import TensorKernelBound
import FourBlockCollision
import Mathlib.Data.ZMod.Basic
open scoped BigOperators
open Finset
namespace StencilPSD
theorem block_kernel_bound {A R E : Type*} [Fintype A] [DecidableEq A]
    [Fintype R] [DecidableEq R] [Fintype E] [DecidableEq E]
    (Q : Matrix A A ℝ) (hQ : Q.PosSemidef) (W : A→R→ℤ)
    (g : A×A→E) (diff : E→R→ℤ) (z : E)
    (hd : ∀ x y v, diff (g (x,y)) v = W x v-W y v)
    (hz : ∀ v,diff z v=0)
    (hzu : ∀ d,(∀ v,diff d v=0)→d=z)
    (hs : ∀ d,fiberWeight g (fun p=>Q p.1 p.2) d ≠ 0 →
      ∃ p q : R×R, ∀ v,diff d v=deltaDigit p q v)
    (a : R→ℤ) (D m : ℕ) (ha : ∀ r,0≤a r ∧ a r≤(D:ℤ))
    (hinj : Function.Injective (blockVal a m)) :
    (∑ x : A,∑ y : A,Q x y)^m ≤ (((4:ℕ)^m-1)*D+1:ℕ) *
      (fiberWeight g (fun p=>Q p.1 p.2) z)^m := by
  let N : ℕ := ((4:ℕ)^m-1)*D+1
  have hN : N ≠ 0 := by dsimp [N]; omega
  let : NeZero N := ⟨hN⟩
  have hn : (N:ℤ) = ((4:ℤ)^m-1)*(D:ℤ)+1 := by
    unfold N
    have h4 : 1 ≤ (4:ℕ)^m := by
      have hpos : 0 < (4:ℕ)^m := by positivity
      omega
    push_cast [Nat.cast_sub h4]
    rfl
  let val : (Fin m→A)→ℤ := fun w=>∑ i : Fin m,(4:ℤ)^i.val*(∑ v : R,W (w i) v*a v)
  let f : (Fin m→A)→ZMod N := fun w=>(val w:ZMod N)
  let P : (Fin m→E)→Prop := fun d=>
    (∑ i : Fin m,(4:ℤ)^i.val*(∑ v : R,diff (d i) v*a v)) % (N:ℤ)=0
  have hf : ∀ x y,f x=f y ↔ P (fun i=>g (x i,y i)) := by
    intro x y
    dsimp [f,P]
    rw [ZMod.intCast_eq_intCast_iff',Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have he : val x-val y=∑ i : Fin m,(4:ℤ)^i.val*(∑ v : R,diff (g (x i,y i)) v*a v) := by
      simp only [val,← Finset.sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      apply congrArg (fun x : ℤ => (4:ℤ)^i.val*x)
      apply sum_congr rfl
      intro v _
      rw [hd,sub_mul]
    rw [he]
  have hP0 : P (fun _=>z) := by simp [P,hz]
  have hsup : ∀ d,P d → (∀ i,fiberWeight g (fun p=>Q p.1 p.2) (d i) ≠ 0) → d=(fun _=>z) := by
    intro d hp hw
    choose p q hpq using fun i=>hs (d i) (hw i)
    have hm : (∑ i : Fin m,(4:ℤ)^i.val*(∑ v : R,deltaDigit (p i) (q i) v*a v)) %
        (((4:ℤ)^m-1)*(D:ℤ)+1)=0 := by
      change (∑ i : Fin m,(4:ℤ)^i.val*(∑ v : R,diff (d i) v*a v)) % (N:ℤ)=0 at hp
      simpa only [hn,hpq] using hp
    have hzero := collision_digits_zero a (D:ℤ) m p q ha hinj hm
    funext i
    apply hzu
    intro v
    rw [hpq,hzero]
  have hb := tensor_kernel_bound Q hQ m g f P z hP0 hf hsup
  simpa only [ZMod.card] using hb
end StencilPSD
#print axioms StencilPSD.block_kernel_bound
