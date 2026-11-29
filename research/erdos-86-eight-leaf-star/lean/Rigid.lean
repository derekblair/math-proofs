import CubeExtension
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped BigOperators
open Finset
namespace CubeExtension

def sign (a : Bool) : ℚ := if a then 1 else -1
def faceSum (f : Bool × Bool × Bool × Bool) : ℚ :=
  sign f.1 + sign f.2.1 + sign f.2.2.1 + sign f.2.2.2

theorem even_face_nonpos (f : Bool × Bool × Bool × Bool)
    (h : oddFace f = false) (g : f ≠ (true,true,true,true)) : faceSum f ≤ 0 := by
  obtain ⟨a,b,c,d⟩ := f
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | contradiction | norm_num [faceSum, sign]

def corners (f : Bool × Bool × Bool × Bool) : ℚ :=
  (sign f.1 + sign f.2.1) * (sign f.2.2.1 + sign f.2.2.2)

theorem odd_face_zero (f : Bool × Bool × Bool × Bool)
    (h : oddFace f = true) : corners f = 0 := by
  obtain ⟨a,b,c,d⟩ := f
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | contradiction | norm_num [corners, sign]

theorem flip_invol {n} (i : Fin n) : Function.Involutive (fun x : Vertex n => flip x i) := by
  intro x
  funext j
  by_cases h : j = i <;> simp [flip, h]

theorem flip_comm {n} (x : Vertex n) (i j : Fin n) :
    flip (flip x i) j = flip (flip x j) i := by
  funext k
  by_cases h : i = j
  · subst j
    rfl
  by_cases hi : k = i
  · subst k
    simp [flip, h]
  by_cases hj : k = j
  · subst k
    simp [flip, Ne.symm h]
  simp [flip, hi, hj]

def flipEquiv {n} (i : Fin n) : Vertex n ≃ Vertex n :=
  (flip_invol i).toPerm

theorem sum_flip {n} (i : Fin n) (f : Vertex n → ℚ) :
    (∑ x : Vertex n, f (flip x i)) = ∑ x : Vertex n, f x :=
  (flipEquiv i).sum_comp f

def meanSum {n} (e : Vertex n → Fin n → Bool) (i : Fin n) : ℚ :=
  ∑ x : Vertex n, sign (e x i)

theorem even_pair {n} (e : Vertex n → Fin n → Bool) (hf : SquareFree e)
    (i j : Fin n) (ij : i < j) (h : ∀ x, oddFace (face e x i j) = false) :
    meanSum e i + meanSum e j ≤ 0 := by
  have H := Finset.sum_nonpos (s := (univ : Finset (Vertex n)))
    (fun x _ => even_face_nonpos (face e x i j) (h x) (hf x i j ij))
  simp only [faceSum, face, sum_add_distrib] at H
  rw [sum_flip j (fun x => sign (e x i)), sum_flip i (fun x => sign (e x j))] at H
  unfold meanSum
  linarith

theorem odd_pair {n} (e : Vertex n → Fin n → Bool) (hs : Sym e)
    (i j : Fin n) (h : ∀ x, oddFace (face e x i j) = true) :
    (∑ x : Vertex n, sign (e x i) * sign (e x j)) = 0 := by
  let F (x : Vertex n) := sign (e x i) * sign (e x j)
  have h1 (x : Vertex n) : sign (e x i) * sign (e (flip x i) j) = F (flip x i) := by
    simp [F, hs x i]
  have h2 (x : Vertex n) : sign (e (flip x j) i) * sign (e x j) = F (flip x j) := by
    simp [F, hs x j]
  have h3 (x : Vertex n) :
      sign (e (flip x j) i) * sign (e (flip x i) j) = F (flip (flip x j) i) := by
    unfold F
    rw [hs (flip x j) i]
    have H : e (flip (flip x j) i) j = e (flip x i) j := by
      rw [flip_comm x j i, hs (flip x i) j]
    rw [H]
  have H (x : Vertex n) : F x + F (flip x i) + F (flip x j) + F (flip (flip x j) i) = 0 := by
    rw [← h1, ← h2, ← h3]
    have z := odd_face_zero _ (h x)
    simp only [corners, face, add_mul, mul_add] at z
    simp only [F]
    linarith
  have C := Finset.sum_congr (s₁ := (univ : Finset (Vertex n))) rfl (fun x _ => H x)
  simp only [sum_add_distrib, sum_const_zero] at C
  rw [sum_flip j (fun x => F (flip x i)), sum_flip i F, sum_flip j F] at C
  change (∑ x : Vertex n, F x) = 0
  linarith

#print axioms even_pair
#print axioms odd_pair

theorem sign_sq (a : Bool) : sign a ^ 2 = 1 := by cases a <;> decide

theorem parity_rigid_square {n} (e : Vertex n → Fin n → Bool) (hs : Sym e) (hf : SquareFree e)
    (rigid : ∀ i j, i < j → ∃ b, ∀ x, oddFace (face e x i j) = b)
    (pos : 0 ≤ ∑ i, meanSum e i) :
    (∑ i, meanSum e i) ^ 2 ≤ (Fintype.card (Vertex n) : ℚ)^2 * n := by
  let s : Finset (Fin n) := univ.filter (fun i => 0 < meanSum e i)
  let F (i : Fin n) (x : Vertex n) := sign (e x i)
  let M := (Fintype.card (Vertex n) : ℚ)
  have off (i j : Fin n) (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
      (∑ x : Vertex n, F i x * F j x) = 0 := by
    have hpos : 0 < meanSum e i + meanSum e j :=
      add_pos (mem_filter.mp hi).2 (mem_filter.mp hj).2
    rcases lt_or_gt_of_ne hne with h|h
    · obtain ⟨b,hb⟩ := rigid i j h
      cases b
      · exact (not_lt_of_ge (even_pair e hf i j h hb) hpos).elim
      · exact odd_pair e hs i j hb
    · obtain ⟨b,hb⟩ := rigid j i h
      cases b
      · rw [add_comm] at hpos
        exact (not_lt_of_ge (even_pair e hf j i h hb) hpos).elim
      · simpa only [F, mul_comm] using odd_pair e hs j i hb
  have diag (i : Fin n) : (∑ x : Vertex n, F i x * F i x) = M := by
    simp [F, ← pow_two, sign_sq, M]
  have moment : (∑ x : Vertex n, (∑ i ∈ s, F i x)^2) = (s.card : ℚ)*M := by
    calc
      _ = ∑ x : Vertex n, ∑ i ∈ s, ∑ j ∈ s, F i x * F j x := by
        simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      _ = ∑ i ∈ s, ∑ j ∈ s, ∑ x : Vertex n, F i x * F j x := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = _ := by
        calc
          _ = ∑ _i ∈ s, M := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => off i j hi hj (Ne.symm hji))]
            exact diag i
          _ = _ := by simp
  have weight : (∑ i, meanSum e i) ≤ ∑ i ∈ s, meanSum e i := by
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i hi
    by_cases h : 0 < meanSum e i
    · simp [h]
    · simpa [h] using le_of_not_gt h
  have total : (∑ i ∈ s, meanSum e i) = ∑ x : Vertex n, ∑ i ∈ s, F i x := Finset.sum_comm
  have CS := sum_mul_sq_le_sq_mul_sq (R := ℚ) (univ : Finset (Vertex n))
      (fun _ => 1) (fun x => ∑ i ∈ s, F i x)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at CS
  change (∑ x : Vertex n, ∑ i ∈ s, F i x)^2 ≤ M * _ at CS
  rw [moment, ← total] at CS
  calc
    _ ≤ (∑ i ∈ s, meanSum e i)^2 := by nlinarith
    _ ≤ M * ((s.card : ℚ)*M) := CS
    _ = M^2 * (s.card : ℚ) := by ring
    _ ≤ M^2 * n := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg M)
      exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin n))

#print axioms parity_rigid_square
end CubeExtension
