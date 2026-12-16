import Rigid

open scoped BigOperators
open Finset
namespace CubeExtension
variable {n : ℕ}

def isign (b : Bool) : ℤ := if b then 1 else -1

def ffOp (e : Vertex n → Fin n → Bool) (f : Vertex n → ℤ) (x : Vertex n) : ℤ :=
  ∑ i, isign (e x i) * f (flip x i)

def ffTerm (e : Vertex n → Fin n → Bool) (f : Vertex n → ℤ)
    (x : Vertex n) (i j : Fin n) : ℤ :=
  isign (e x i) * isign (e (flip x i) j) * f (flip (flip x i) j)

theorem ff_bool_cancel (a b c d : Bool)
    (h : oddFace (a,b,c,d) = true) : isign a * isign d + isign c * isign b = 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | contradiction | decide

theorem ff_skew (e : Vertex n → Fin n → Bool) (f : Vertex n → ℤ) (x : Vertex n) (i j : Fin n)
    (h : oddFace (face e x i j) = true) :
    ffTerm e f x i j + ffTerm e f x j i = 0 := by
  unfold ffTerm
  rw [flip_comm x j i, ← add_mul]
  rw [ff_bool_cancel _ _ _ _ h, zero_mul]

theorem ff_diag (e : Vertex n → Fin n → Bool) (sym : Sym e) (f : Vertex n → ℤ)
    (x : Vertex n) (i : Fin n) : ffTerm e f x i i = f x := by
  unfold ffTerm
  rw [sym x i, (show flip (flip x i) i = x from flip_invol i x)]
  cases e x i <;> simp [isign]

theorem ff_square (e : Vertex n → Fin n → Bool) (sym : Sym e)
    (fr : ∀ i j, i < j → ∀ x, oddFace (face e x i j) = true)
    (f : Vertex n → ℤ) (x : Vertex n) : ffOp e (ffOp e f) x = (n : ℤ)*f x := by
  have skew (i j : Fin n) (h : i ≠ j) :
      ffTerm e f x i j + ffTerm e f x j i = 0 := by
    rcases lt_or_gt_of_ne h with hij | hji
    · exact ff_skew e f x i j (fr i j hij x)
    · rw [add_comm]
      exact ff_skew e f x j i (fr j i hji x)
  have pair (i j : Fin n) :
      ffTerm e f x i j + ffTerm e f x j i = if i=j then 2*f x else 0 := by
    by_cases h : i=j
    · subst j
      simp [ff_diag e sym, two_mul]
    · simp only [if_neg h, skew i j h]
  have sumPair :
      (∑ i : Fin n, ∑ j : Fin n, (ffTerm e f x i j + ffTerm e f x j i)) = 2*((n : ℤ)*f x) := by
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n, if i=j then 2*f x else 0 := by simp_rw [pair]
      _ = _ := by
        simp [mul_left_comm]
  have expand : ffOp e (ffOp e f) x = ∑ i : Fin n, ∑ j : Fin n, ffTerm e f x i j := by
    simp only [ffOp, ffTerm, Finset.mul_sum, mul_assoc]
  simp only [Finset.sum_add_distrib] at sumPair
  rw [Finset.sum_comm (f := fun i j => ffTerm e f x j i)] at sumPair
  rw [expand]
  omega

theorem ff_symmetric (e : Vertex n → Fin n → Bool) (sym : Sym e)
    (f g : Vertex n → ℤ) :
    (∑ x, g x * ffOp e f x) = ∑ x, f x * ffOp e g x := by
  simp only [ffOp, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x i => g x * (isign (e x i) * f (flip x i))),
      Finset.sum_comm (f := fun x i => f x * (isign (e x i) * g (flip x i)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← (flipEquiv i).sum_comp (fun x => g x * (isign (e x i) * f (flip x i)))]
  apply Finset.sum_congr rfl
  intro x _
  change g (flip x i) * (isign (e (flip x i) i) * f (flip (flip x i) i)) =
    f x * (isign (e x i) * g (flip x i))
  rw [← sym x i, (show flip (flip x i) i = x from flip_invol i x)]
  ring

theorem ff_moment (e : Vertex n → Fin n → Bool) (sym : Sym e)
    (fr : ∀ i j, i < j → ∀ x, oddFace (face e x i j) = true) (f : Vertex n → ℤ) :
    (∑ x, ffOp e f x ^ 2) = (n : ℤ) * ∑ x, f x ^ 2 := by
  calc
    _ = ∑ x, ffOp e f x * ffOp e f x := by simp [pow_two]
    _ = ∑ x, f x * ffOp e (ffOp e f) x := ff_symmetric e sym f (ffOp e f)
    _ = _ := by
      simp_rw [ff_square e sym fr, Finset.mul_sum, pow_two]
      apply Finset.sum_congr rfl
      intro x _
      ring

#print axioms ff_moment
end CubeExtension
