import BaseFour
open scoped BigOperators
open Finset
namespace StencilPSD

def blockVal {R : Type*} (a : R→ℤ) (m : ℕ) (w : Fin m→R×R) : ℤ :=
  ∑ i : Fin m,(4:ℤ)^i.val*(a (w i).1+2*a (w i).2)

theorem geo_four (m : ℕ) : (∑ i : Fin m,3*(4:ℤ)^i.val)=(4:ℤ)^m-1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
    have he : (∑ i : Fin m,3*((4:ℤ)^i.val*4))=4*(∑ i : Fin m,3*(4:ℤ)^i.val) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [he,ih]
    ring

theorem block_range {R : Type*} (a : R→ℤ) (D : ℤ) (m : ℕ) (w : Fin m→R×R)
    (ha : ∀ r,0 ≤ a r ∧ a r ≤ D) :
    0 ≤ blockVal a m w ∧ blockVal a m w ≤ ((4:ℤ)^m-1)*D := by
  unfold blockVal
  constructor
  · apply sum_nonneg
    intro i _
    positivity [show 0 ≤ a (w i).1 from (ha _).1,show 0 ≤ a (w i).2 from (ha _).1]
  · calc
      _ ≤ ∑ i : Fin m,(4:ℤ)^i.val*(3*D) := sum_le_sum (fun i _=> 
        mul_le_mul_of_nonneg_left (by linarith [(ha (w i).1).2,(ha (w i).2).2]) (by positivity))
      _ = (∑ i : Fin m,3*(4:ℤ)^i.val)*D := by
        rw [Finset.sum_mul]
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [geo_four]

theorem block_mod_injective {R : Type*} (a : R→ℤ) (D : ℤ) (m : ℕ)
    (ha : ∀ r,0 ≤ a r ∧ a r ≤ D) (hinj : Function.Injective (blockVal a m)) :
    Function.Injective (fun w => blockVal a m w % (((4:ℤ)^m-1)*D+1)) := by
  intro w z he
  have h1 := block_range a D m w ha
  have h2 := block_range a D m z ha
  dsimp at he
  rw [Int.emod_eq_of_lt h1.1 (by omega),Int.emod_eq_of_lt h2.1 (by omega)] at he
  exact hinj he

def deltaDigit {R : Type*} [DecidableEq R] (p q : R×R) (v : R) : ℤ :=
  (if p.1=v then 1 else 0) - (if q.1=v then 1 else 0) +
   2*((if p.2=v then 1 else 0) - (if q.2=v then 1 else 0))

theorem dot_delta {R : Type*} [Fintype R] [DecidableEq R] (a : R→ℤ) (p q : R×R) :
    ∑ v : R, deltaDigit p q v * a v = a p.1+2*a p.2-(a q.1+2*a q.2) := by
  simp only [deltaDigit,add_mul,sub_mul,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.mul_sum,ite_mul,one_mul,zero_mul]
  simp
  ring

theorem collision_digits_zero {R : Type*} [Fintype R] [DecidableEq R]
    (a : R→ℤ) (D : ℤ) (m : ℕ) (p q : Fin m→R×R)
    (ha : ∀ r,0 ≤ a r ∧ a r ≤ D) (hinj : Function.Injective (blockVal a m))
    (hmod : ((∑ i : Fin m,(4:ℤ)^i.val*(∑ v : R,deltaDigit (p i) (q i) v*a v)) %
      (((4:ℤ)^m-1)*D+1))=0) :
    ∀ i v,deltaDigit (p i) (q i) v=0 := by
  have he : (∑ i : Fin m,(4:ℤ)^i.val*(∑ v : R,deltaDigit (p i) (q i) v*a v))=
      blockVal a m p-blockVal a m q := by
    unfold blockVal
    simp only [dot_delta,mul_sub,Finset.sum_sub_distrib]
  rw [he] at hmod
  have heq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hmod
  have hp : p=q := block_mod_injective a D m ha hinj heq
  subst q
  intro i v
  simp [deltaDigit]

end StencilPSD
#print axioms StencilPSD.block_mod_injective
#print axioms StencilPSD.collision_digits_zero
