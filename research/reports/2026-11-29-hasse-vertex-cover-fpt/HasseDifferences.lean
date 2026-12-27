import Mathlib

/-! Integer forward differences shared by the packed grid calculation
and the sign test for ordinary system determinants. -/
namespace HasseCounting.Stack.Differences

/-- The first column of the table of successive differences. -/
def difference : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f => f
  | j+1, f => difference j (fun a => f (a+1) - f a)

theorem change_one (j : ℕ) (f : ℕ → ℤ) (a : ℕ) :
    difference (j+1) f a = difference j f (a+1) - difference j f a := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih => exact ih (fun b => f (b+1) - f b)

theorem linear (j n : ℕ) (c : ℕ → ℤ) (f : ℕ → ℕ → ℤ) (a : ℕ) :
    difference j (fun b => ∑ i ∈ Finset.range n, c i * f i b) a =
      ∑ i ∈ Finset.range n, c i * difference j (f i) a := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    rw [change_one,ih,ih,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [change_one,mul_sub]

/-- In the product rule all differences of the linear factor above
order one vanish. -/
theorem affine_mul (f g : ℕ → ℤ) (s : ℤ) (step : ∀ a, f (a+1) = f a + s) (j a : ℕ) :
    difference (j+1) (fun b => f b * g b) a =
      f a * difference (j+1) g a + ((j : ℤ)+1)*s * difference j g (a+1) := by
  induction j generalizing a with
  | zero =>
    simp only [change_one,difference,step a,Nat.cast_zero]
    ring
  | succ j ih =>
    rw [change_one (j+1) (fun b => f b * g b),ih,ih,
      change_one (j+1) g,change_one j g (a+1),step a]
    push_cast
    ring

/-- A sign certificate at one integer controls every later integer.
The multiplier σ selects a sign. Only the head must be strictly positive. -/
theorem rows_from {d first : ℕ} {f : ℕ → ℤ} {σ : ℤ}
    (stop : ∀ a, difference (d+1) f a = 0)
    (head : 0 < σ * f first) (row : ∀ j ≤ d, 0 ≤ σ * difference j f first)
    (t : ℕ) (ht : first ≤ t) : 0 < σ * f t ∧ ∀ j ≤ d, 0 ≤ σ * difference j f t := by
  have allRows (b : ℕ) : 0 < σ * f (first+b) ∧
      ∀ j ≤ d, 0 ≤ σ * difference j f (first+b) := by
    induction b with
    | zero => exact ⟨head,row⟩
    | succ b ih =>
      have next (j : ℕ) (hj : j ≤ d) : 0 ≤ σ * difference (j+1) f (first+b) := by
        by_cases last : j = d
        · rw [last,stop,mul_zero] <;> exact le_rfl
        · exact ih.2 _ (by omega)
      have grows (j : ℕ) (hj : j ≤ d) :
          σ * difference j f (first+b) ≤ σ * difference j f (first+b+1) := by
        have h := next j hj
        rwa [change_one,mul_sub,sub_nonneg] at h
      exact ⟨ih.1.trans_le (grows 0 (Nat.zero_le _)),fun j hj => (ih.2 j hj).trans (grows j hj)⟩
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ht
  exact allRows b

theorem positive_from {d first : ℕ} {f : ℕ → ℤ} {σ : ℤ}
    (stop : ∀ a, difference (d+1) f a = 0)
    (head : 0 < σ * f first) (row : ∀ j ≤ d, 0 ≤ σ * difference j f first)
    (t : ℕ) (ht : first ≤ t) : 0 < σ * f t :=
  (rows_from stop head row t ht).1

end HasseCounting.Stack.Differences
