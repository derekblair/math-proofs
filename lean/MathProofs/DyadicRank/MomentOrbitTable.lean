import MathProofs.DyadicRank.MomentOrbitSymmetry

/-! One table holds a jump and a least label for each vertex.
Doubling combines two consecutive intervals of equal size. -/
namespace DyadicRank.Sieve.Pinned
variable {n : ℕ}

def jumps (f : Fin n → Fin n) : ℕ → Fin n → Fin n × Fin n
  | 0 => fun x => (f x,x)
  | t+1 =>
    let a := jumps f t
    fun x => ((a (a x).1).1,min (a x).2 (a (a x).1).2)

theorem jumps_next (f : Fin n → Fin n) (t : ℕ) (x : Fin n) :
    (jumps f t x).1 = f^[2^t] x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    change (jumps f t (jumps f t x).1).1 = _
    rw [ih,ih,pow_succ,mul_two,Function.iterate_add_apply]

theorem jumps_hit (f : Fin n → Fin n) (t : ℕ) (x : Fin n) :
    ∃ i : ℕ, (jumps f t x).2 = f^[i] x := by
  induction t generalizing x with
  | zero => exact ⟨0,rfl⟩
  | succ t ih =>
    let y := (jumps f t x).1
    change ∃ i : ℕ, min (jumps f t x).2 (jumps f t y).2 = f^[i] x
    rcases le_total (jumps f t x).2 (jumps f t y).2 with h|h
    · rw [min_eq_left h]
      exact ih x
    · obtain ⟨i,hi⟩ := ih y
      refine ⟨i+2^t,?_⟩
      rw [min_eq_right h,hi,Function.iterate_add_apply,← jumps_next]

theorem jumps_le (f : Fin n → Fin n) (t : ℕ) (x : Fin n) (i : ℕ) (hi : i < 2^t) :
    (jumps f t x).2 ≤ f^[i] x := by
  induction t generalizing x i with
  | zero =>
    have : i = 0 := by rw [pow_zero] at hi; omega
    subst i
    exact le_rfl
  | succ t ih =>
    rw [pow_succ,mul_two] at hi
    change min (jumps f t x).2 (jumps f t (jumps f t x).1).2 ≤ _
    by_cases h : i < 2^t
    · exact (min_le_left _ _).trans (ih x i h)
    · rw [jumps_next]
      have ha := ih (f^[2^t] x) (i-2^t) (by omega)
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel (le_of_not_gt h)] at ha
      exact (min_le_right _ _).trans ha

end DyadicRank.Sieve.Pinned
