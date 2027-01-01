import MathProofs.DyadicRank.SmallPrimes

/-! A shared bit table of composites. For each possible divisor d,
start at d+d and mark successive multiples by addition. There is no
trial division or primality predicate in either loop. -/
namespace DyadicRank.PrimeTable

structure Marks where
  bits : Array Bool
  writes : ℕ

def strike (N d : ℕ) : ℕ → ℕ → Marks → Marks
  | 0, _, a => a
  | k+1, x, a =>
    if x ≤ N then strike N d k (x+d) ⟨a.bits.setIfInBounds x true,a.writes+1⟩
    else a

theorem strike_size (N d k x : ℕ) (a : Marks) :
    (strike N d k x a).bits.size = a.bits.size := by
  induction k generalizing x a with
  | zero => rfl
  | succ k ih =>
    rw [strike]
    split
    · rw [ih, Array.size_setIfInBounds]
    · rfl

theorem strike_mem (N d k x : ℕ) (a : Marks) (ha : a.bits.size = N+1)
    (i : ℕ) (hi : i ≤ N) :
    (strike N d k x a).bits[i]? = some true ↔
      a.bits[i]? = some true ∨ ∃ j < k, x+j*d = i := by
  induction k generalizing x a with
  | zero => simp [strike]
  | succ k ih =>
    rw [strike]
    split
    next hx =>
      rw [ih _ _ (by simp [ha])]
      simp only [Array.getElem?_setIfInBounds, ha, ite_eq_left (Nat.lt_succ_of_le hx)]
      constructor
      · rintro (h|⟨j,hj,he⟩)
        · split at h
          next he => exact Or.inr ⟨0,by omega,by simpa using he⟩
          next => exact Or.inl h
        · exact Or.inr ⟨j+1,by omega,by rw [Nat.succ_mul]; omega⟩
      · rintro (h|⟨j,hj,he⟩)
        · left; split <;> first | rfl | exact h
        · cases j with
          | zero =>
            simp only [zero_mul,add_zero] at he
            exact Or.inl (by rw [ite_eq_left he])
          | succ j =>
            rw [Nat.succ_mul] at he
            exact Or.inr ⟨j,by omega,by omega⟩
    next hx =>
      exact ⟨Or.inl,fun h => h.elim id fun ⟨j,_,_⟩ => by omega⟩

theorem strike_cost (N d k x : ℕ) (a : Marks) (hd : 0 < d) (hx : d ≤ x) :
    (strike N d k x a).writes ≤ a.writes + N/d := by
  suffices (strike N d k x a).writes ≤ a.writes + ((N+d-x)/d) by
    exact this.trans (Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _)
  clear hx
  induction k generalizing x a with
  | zero => simp [strike]
  | succ k ih =>
    rw [strike]
    split
    next h =>
      have ht := ih (x+d) ⟨a.bits.setIfInBounds x true,a.writes+1⟩
      rw [show N+d-(x+d) = N-x by omega] at ht
      rw [show N+d-x = N-x+d by omega,Nat.add_div_right _ hd]
      dsimp only at ht
      omega
    next => exact Nat.le_add_right _ _

def cross (N d : ℕ) (a : Marks) := strike N d N (d+d) a

theorem cross_mem (N d : ℕ) (a : Marks) (ha : a.bits.size = N+1)
    (i : ℕ) (hi : i ≤ N) (hd : 2 ≤ d) :
    (cross N d a).bits[i]? = some true ↔
      a.bits[i]? = some true ∨ (d ∣ i ∧ d < i) := by
  rw [cross,strike_mem _ _ _ _ _ ha i hi]
  apply or_congr_right
  constructor
  · rintro ⟨j,hj,he⟩
    exact ⟨⟨j+2,by rw [mul_add,mul_comm d j]; omega⟩,by omega⟩
  · rintro ⟨⟨j,rfl⟩,h⟩
    have hj : 2 ≤ j := by
      by_contra! hj
      have := Nat.mul_le_mul_left d (show j ≤ 1 by omega)
      omega
    have hu := Nat.le_mul_of_pos_left j (show 0 < d by omega)
    refine ⟨j-2,by omega,?_⟩
    rw [mul_comm (j-2), Nat.mul_sub_left_distrib]
    have := Nat.mul_le_mul_left d hj
    omega

end DyadicRank.PrimeTable
