import MathProofs.PolyspacePoset.Price

/-! Rational threshold comparison for both sides of the midpoint.
The ceiling costs a factor of at most two, including for odd orders. -/

namespace PolyspacePoset

open Finset

def rate : ℚ := 24889/10000

private theorem dense {m n : ℕ} (h : 7*n ≤ 64*m) :
    (5/2:ℚ)^n * (24/25)^m ≤ rate^n := by
  have cut : (5/2:ℚ)^64 * (24/25)^7 ≤ rate^64 := by norm_num [rate]
  apply (pow_le_pow_iff_left₀ (by positivity) (by unfold rate; positivity) (by decide : 64 ≠ 0)).mp
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm n 64,mul_comm m 64]
  calc
    _ ≤ (5/2:ℚ)^(64*n) * (24/25)^(7*n) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (by positivity)
    _ ≤ _ := by rw [pow_mul,pow_mul,pow_mul,← mul_pow]; exact pow_le_pow_left₀ (by positivity) cut n

private theorem sparse {m n : ℕ} (h : 64*m ≤ 7*n) :
    (16/3:ℚ)^n * (95/48)^(2*m) ≤ (rate^n)^2 := by
  have cut : (16/3:ℚ)^64 * (95/48)^14 ≤ rate^128 := by norm_num [rate]
  apply (pow_le_pow_iff_left₀ (by positivity) (by unfold rate; positivity) (by decide : 64 ≠ 0)).mp
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,mul_comm n 64,
    show n*(2*64) = 128*n by omega]
  calc
    _ ≤ (16/3:ℚ)^(64*n) * (95/48)^(14*n) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    _ ≤ _ := by rw [pow_mul,pow_mul,pow_mul,← mul_pow]; exact pow_le_pow_left₀ (by positivity) cut n

private theorem rate_A {m n d : ℕ} (h : 7*n ≤ 64*m) (hm : 2*m ≤ n) (hd : 2*d ≤ n+1) :
    (4:ℚ)^d * ((3/2)^m * (5/4)^(n-2*m)) ≤ 2 * rate^n := by
  have le : (4:ℚ)^d ≤ 2 * 2^n := by
    rw [show (4:ℚ) = 2^2 by norm_num, ← pow_mul, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) hd
  apply le_trans (mul_le_mul_of_nonneg_right le (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left (dense h) (by norm_num))
  have eq : (3/2:ℚ)^m * (5/4)^(n-2*m) = (5/4)^n * (24/25)^m := by
    rw [show (3/2:ℚ) = (5/4)^2 * (24/25) by norm_num, mul_pow, ← pow_mul,
      mul_right_comm, ← pow_add, Nat.add_sub_of_le hm]
  rw [eq,show (5/2:ℚ) = 2 * (5/4) by norm_num,mul_pow]
  exact le_of_eq (by ring)

private theorem rate_B {m n u d : ℕ} (h : 64*m ≤ 7*n) (hn : 2*m+u = n)
    (hd : 2*d ≤ n+1) :
    (3:ℚ)^d * ((4/3)^u * (95/27)^m) ≤ 2 * rate^n := by
  have le : ((3:ℚ)^d)^2 ≤ 4 * 3^n := by
    rw [← pow_mul,mul_comm d 2]
    apply le_trans (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3) hd)
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have eq : (4/3:ℚ)^u * (95/27)^m = (4/3)^n * (95/48)^m := by
    rw [show (95/27:ℚ) = (4/3)^2 * (95/48) by norm_num, mul_pow, ← pow_mul,
      ← mul_assoc, ← pow_add, Nat.add_comm u,hn]
  rw [eq]
  apply (pow_le_pow_iff_left₀ (by positivity) (by unfold rate; positivity) (by decide : 2 ≠ 0)).mp
  rw [mul_pow,mul_pow (2:ℚ)]
  apply le_trans (mul_le_mul_of_nonneg_right le (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left (sparse h) (by positivity))
  rw [show (16/3:ℚ) = 3 * (4/3)^2 by norm_num,mul_pow (3:ℚ),
    mul_pow ((4/3:ℚ)^n),← pow_mul,← pow_mul,← pow_mul,
    Nat.mul_comm m 2, Nat.mul_comm n 2]
  exact le_of_eq (by ring)

variable {α : Type*} [DecidableEq α] [PartialOrder α] {P Q : Finset α} {M : List (α × α)}

theorem Matching.mono (h : Matching P M) (sub : P ⊆ Q) : Matching Q M := by
  induction M generalizing P Q with
  | nil => trivial
  | cons p m ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨hx,hy,lt,hm⟩ := h
    exact ⟨sub hx,sub hy,lt,ih hm (erase_subset_erase _ (erase_subset_erase _ sub))⟩

variable [DecidableLT α] {xs : List α} {d : ℕ}

theorem outer_bound (hn : xs.Nodup) (hp : P ⊆ xs.toFinset) (hd : 2*d ≤ P.card+1) :
    outerWork xs P d ≤ overhead P.card * (2 * rate^P.card) := by
  obtain ⟨V,U,M,rfl,dis,hu,hm,sz⟩ := matching_exists P
  have h := hm.mono (show V ⊆ V ∪ U from subset_union_left)
  have he : 2*M.length + U.card = (V ∪ U).card := by rw [card_union_of_disjoint dis,sz]
  have ov := overhead_mono (show d ≤ (V ∪ U).card by omega)
  rcases le_total (7*(V ∪ U).card) (64*M.length) with denseCase|sparseCase
  · apply (outer_A hn hp h d).trans
    rw [mul_assoc]
    exact mul_le_mul ov (rate_A denseCase h.size hd) (by positivity) (by unfold overhead; positivity)
  · apply (outer_B hn hp hm hu dis sz d).trans
    rw [mul_assoc]
    exact mul_le_mul ov (rate_B sparseCase he hd) (by positivity) (by unfold overhead; positivity)

end PolyspacePoset
