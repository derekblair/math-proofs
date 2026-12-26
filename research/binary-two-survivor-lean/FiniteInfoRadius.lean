import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace FiniteInfoRadius

open scoped BigOperators

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {A B : Type*} [Fintype A] [Fintype B]

/-- A finite probability mass function. -/
def Mass (p : B → R) : Prop := (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1

/-- Output distribution under the input prior. -/
def marginal (p : A → R) (W : A → B → R) (y : B) : R :=
  ∑ x, p x * W x y

def ent (lg : R → R) (w : B → R) : R :=
  -(∑ y, w y * lg (w y))

def kl (lg : R → R) (w q : B → R) : R :=
  ∑ y, w y * (lg (w y) - lg (q y))

def mutualInfo (lg : R → R) (p : A → R) (W : A → B → R) : R :=
  ent lg (marginal p W) - ∑ x, p x * ent lg (W x)

theorem marginal_mass (p : A → R) (W : A → B → R)
    (hp : Mass p) (hW : ∀ x, Mass (W x)) : Mass (marginal p W) := by
  refine ⟨fun y => Finset.sum_nonneg (fun x _ => mul_nonneg (hp.1 x) ((hW x).1 y)), ?_⟩
  calc
    ∑ y, marginal p W y = ∑ x, ∑ y, p x * W x y := Finset.sum_comm
    _ = ∑ x, p x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum, (hW x).2, mul_one]
    _ = 1 := hp.2

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem radius_identity (lg : R → R) (p : A → R) (W : A → B → R) (q : B → R) :
    (∑ x, p x * kl lg (W x) q) =
      mutualInfo lg p W + kl lg (marginal p W) q := by
  have hxy : (∑ x, p x * ∑ y, W x y * lg (q y)) =
      ∑ y, marginal p W y * lg (q y) := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [marginal, Finset.sum_mul]
  simp only [kl, ent, mutualInfo, mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
  rw [hxy]
  ring

/-- Gibbs inequality for explicit finite masses; log axioms are used only on positive inputs. -/
theorem kl_nonneg (lg : R → R)
    (hpoint : ∀ {r s : R}, 0 < r → 0 < s → r-s ≤ r*(lg r-lg s))
    (w q : B → R) (hw : Mass w) (hq : Mass q) (hpos : ∀ y, 0 < q y) :
    0 ≤ kl lg w q := by
  have he (y : B) : w y - q y ≤ w y * (lg (w y) - lg (q y)) := by
    rcases eq_or_lt_of_le (hw.1 y) with heq | hlt
    · rw [← heq, zero_mul, zero_sub]
      exact neg_nonpos.mpr ((hq.1) y)
    · exact hpoint hlt (hpos y)
  have hs := Finset.sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset B)) => he y)
  simpa [kl, Finset.sum_sub_distrib, hw.2, hq.2] using hs

def CapacityAt (lg : R → R) (W : A → B → R) (r : R) : Prop :=
  (∀ p : A → R, Mass p → mutualInfo lg p W ≤ r) ∧
  ∃ p : A → R, Mass p ∧ mutualInfo lg p W = r

theorem information_radius_certificate (lg : R → R)
    (hpoint : ∀ {r s : R}, 0 < r → 0 < s → r-s ≤ r*(lg r-lg s))
    (W : A → B → R) (hW : ∀ x, Mass (W x)) (q : B → R) (hq : Mass q)
    (hpos : ∀ y, 0 < q y) (r : R) (hbound : ∀ x, kl lg (W x) q ≤ r)
    (p₀ : A → R) (hp₀ : Mass p₀) (hout : marginal p₀ W = q)
    (htie : ∀ x, p₀ x ≠ 0 → kl lg (W x) q = r) : CapacityAt lg W r := by
  constructor
  · intro p hp
    have hk := kl_nonneg lg hpoint (marginal p W) q (marginal_mass p W hp hW) hq hpos
    have hb : (∑ x, p x * kl lg (W x) q) ≤ r := calc
      _ ≤ ∑ x, p x * r := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hbound x) (hp.1 x))
      _ = r := by rw [← Finset.sum_mul, hp.2, one_mul]
    rw [radius_identity] at hb
    linarith
  · refine ⟨p₀,hp₀,?_⟩
    have ht : (∑ x, p₀ x * kl lg (W x) q) = r := calc
      _ = ∑ x, p₀ x * r := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : p₀ x = 0
        · simp [hx]
        · rw [htie x hx]
      _ = r := by rw [← Finset.sum_mul, hp₀.2, one_mul]
    rw [radius_identity, hout] at ht
    simpa [kl] using ht

#print axioms marginal_mass
#print axioms radius_identity
#print axioms kl_nonneg
#print axioms information_radius_certificate
end FiniteInfoRadius


namespace FiniteInfoRadius

open scoped BigOperators

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def row4 (a b c d : R) : Fin 4 → R :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))

theorem row4_mass (a b c d : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b+c+d=1) : Mass (row4 a b c d) := by
  refine ⟨?_,?_⟩
  · intro i
    fin_cases i <;> assumption
  · simp [Fin.sum_univ_succ, row4]
    linarith

theorem kl_row4 (lg : R → R) (a b d t u v : R) (hs : d+t+u+v=1) :
    kl lg (row4 d t u v) (row4 a b b a) =
      -lg a - ent lg (row4 d t u v) + (lg a-lg b)*(t+u) := by
  have hsum : (d+t+u+v)*lg a = lg a := by rw [hs, one_mul]
  simp [kl, ent, Fin.sum_univ_succ, row4]
  nlinarith only [hsum]

theorem coalesced_entropy (lg : R → R)
    (hlog : ∀ {x y}, 0 < x → x ≤ y → lg x ≤ lg y)
    (d t u v : R) (ht : 0 ≤ t) (hu : 0 ≤ u) :
      ent lg (row4 d (t+u) 0 v) ≤ ent lg (row4 d t u v) := by
  have h (x : R) (hx : 0 ≤ x) (hxs : x ≤ t+u) : x * lg x ≤ x * lg (t+u) := by
    rcases eq_or_lt_of_le hx with hz|hp
    · rw [← hz, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hlog hp hxs) hx
  have ht' := h t ht (le_add_of_nonneg_right hu)
  have hu' := h u hu (le_add_of_nonneg_left ht)
  simp [ent, Fin.sum_univ_succ, row4, add_mul]
  linarith

theorem row_coalescence_bound (lg : R → R)
    (hlog : ∀ {x y}, 0 < x → x ≤ y → lg x ≤ lg y)
    (a b d t u v : R) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hs : d+t+u+v=1)
    (hcol : (lg a-lg b)*(t+u) ≤ ent lg (row4 d (t+u) 0 v)) :
    kl lg (row4 d t u v) (row4 a b b a) ≤ -lg a := by
  rw [kl_row4 lg a b d t u v hs]
  have h := coalesced_entropy lg hlog d t u v ht hu
  linarith

#print axioms kl_row4
#print axioms coalesced_entropy
#print axioms row_coalescence_bound
end FiniteInfoRadius
