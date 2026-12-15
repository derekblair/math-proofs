import MathProofs.ATSPCore.Frames

/-! Absorb the overhead in matching invocation and recursive word
call counts. No unit cost for a matching or a word call is assumed. -/
namespace ATSPCore.Stream
open Finset
open scoped Classical

variable {n m a L x : ℕ}

theorem overhead_exp (hm : m ≤ n) (ha : a ≤ n) (hl : L ≤ 1)
    (hx : 1 ≤ x) (hx' : n+1 ≤ 2^x) :
    overhead n m a L ≤ 2^(40*x*x+68*a*x) := by
  let k := Nat.clog 2 ((L+2)*m)
  have hk : k ≤ x+2 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add]
    have := Nat.mul_le_mul_right m hl
    nlinarith
  have u : m+1 ≤ 2^x := by omega
  have v : (L+1)*m+1 ≤ 2^(x+1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_right m hl
    nlinarith
  have w : n+a+1 ≤ 2^(x+1) := by rw [pow_succ]; omega
  have t : 17*a*(L+1) ≤ 34*a := by nlinarith
  have g : (n+a+1)^(17*a*(L+1)) ≤ (2^(x+1))^(34*a) :=
    (Nat.pow_le_pow_left w _).trans (Nat.pow_le_pow_right (by positivity) t)
  calc
    _ ≤ 2^x * 2^(x+1) * (2^1 * (2^(x+1))^(34*a) * 2^((2*k+5)*k)) :=
      Nat.mul_le_mul (Nat.mul_le_mul u v) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 g))
    _ ≤ _ := by
      simp only [← pow_mul,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have z := Nat.mul_le_mul (show 2*k+5 ≤ 2*(x+2)+5 by omega) hk
      nlinarith [Nat.mul_le_mul_left a hx, Nat.mul_le_mul_left x hx]

lemma cube (h : 10 ≤ x) : x^3 ≤ 2^x := by
  induction x,h using Nat.le_induction with
  | base => decide
  | succ x hx ih =>
    rw [pow_succ 2]
    nlinarith [Nat.mul_le_mul_left (x^2) hx, Nat.mul_le_mul_left x hx]

lemma cube_log (h : 10 ≤ Nat.clog 2 (n+1)) :
    Nat.clog 2 (n+1)^3 ≤ 2*n := by
  have pos : 1 < n+1 := by
    by_contra! e
    have q := (Nat.clog_le_iff_le_pow (by decide : 1 < 2) (x := n+1) (y := 0)).mpr (by simpa using e)
    omega
  have lt := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) pos
  apply (cube h).trans
  calc
    _ = 2^((Nat.clog 2 (n+1)).pred+1) := by
      exact congrArg (fun z : ℕ => (2:ℕ)^z) (Nat.succ_pred_eq_of_pos (by omega)).symm
    _ ≤ _ := by rw [pow_succ]; omega

/-- An explicit sufficient large-input condition. -/
def Room (n a : ℕ) : Prop :=
  1048576 ≤ Nat.clog 2 (n+1) ∧ 1048576*a*Nat.clog 2 (n+1) ≤ n

theorem eventual_room (f : ℕ → ℕ)
    (hf : ∀ C, ∃ N, ∀ n ≥ N, C * f n * Nat.clog 2 (n+1) ≤ n) :
    ∃ N, ∀ n ≥ N, Room n (f n) := by
  obtain ⟨N,hn⟩ := hf 1048576
  refine ⟨max N (2^1048576),fun n h => ⟨?_,hn n (le_of_max_le_left h)⟩⟩
  have lo := le_of_max_le_right h
  exact ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (Nat.lt_succ_of_le lo)).le

theorem fixed_room (a : ℕ) : ∃ N, ∀ n ≥ N, Room n a := by
  apply eventual_room (fun _ => a)
  intro C
  refine ⟨2^(2*C*a+10),fun n hn => ?_⟩
  have lo := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (Nat.lt_succ_of_le hn)
  let y := Nat.clog 2 (n+1)
  have lt : 2*C*a+10 < y := lo
  have small : y^3 ≤ 2*n := cube_log (by omega)
  have q : 2*C*a ≤ y^2 := by nlinarith
  nlinarith [Nat.mul_le_mul_right y q]

lemma slack (h : Room n a) : 4096 * (40*Nat.clog 2 (n+1)*Nat.clog 2 (n+1) +
    68*a*Nat.clog 2 (n+1)) ≤ n := by
  obtain ⟨hx,ha⟩ := h
  let x := Nat.clog 2 (n+1)
  have t : x^3 ≤ 2*n := cube_log (by omega)
  have l := Nat.mul_le_mul_right (x^2) hx
  change 1048576*a*x ≤ n at ha
  change 1048576*x^2 ≤ x*x^2 at l
  change 4096*(40*x*x + 68*a*x) ≤ n
  nlinarith

lemma inflate (r : ℚ) (h : 0 ≤ r) (k : ℕ) : 1 + k*r ≤ (1+r)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih h, show 0 ≤ k*r*r by positivity]

lemma power_slack (h : 4096*x ≤ n) :
    (2:ℚ)^x ≤ (1+1/4096)^n := by
  have two : (2:ℚ) ≤ (1+1/4096)^4096 := by
    exact le_trans (by norm_num) (inflate (1/4096) (by norm_num) 4096)
  calc
    _ ≤ ((1+1/4096)^4096)^x := pow_le_pow_left₀ (by norm_num) two _
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) h

theorem absorb (hm : m ≤ n) (hl : L ≤ 1) (h : Room n a) :
    (overhead n m a L : ℚ) ≤ (1+1/4096)^n := by
  apply le_trans _ (power_slack (slack h))
  obtain ⟨hx,ha⟩ := h
  have al : a ≤ n := by
    have := Nat.mul_le_mul_left a hx
    nlinarith
  exact_mod_cast overhead_exp hm al hl (by omega) (Nat.le_pow_clog (by decide : 1 < 2) _)

variable {V : Type} [Fintype V] [Nonempty V]

lemma call_rate (I : Type) [Fintype I] (S : Finset V)
    (h : Room (Fintype.card V) (Fintype.card I)) (hl : L ≤ 1)
    {b r : ℚ} (hb : 0 ≤ b) (hr : b*(1+1/4096) ≤ r)
    (bound : ∀ d s, d ≤ (univ \ S).card → d+s ≤ (L+1)*(univ \ S).card →
      branch S.card (univ \ S).card d s ≤ b^((univ \ S).card+S.card)) :
    (total I S L : ℚ) ≤ r^Fintype.card V := by
  have eq := card_sdiff_add_card_inter (univ : Finset V) S
  rw [univ_inter,card_univ] at eq
  apply (total_bound I S L _ (by positivity) bound).trans
  rw [eq]
  apply (mul_le_mul_of_nonneg_left (absorb (by omega) hl h) (by positivity)).trans
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hr _

/-- The five rates including the enumeration overhead for the two
counted operations. The input-size condition is eventually automatic
for fixed width and whenever width times log n is little-o of n. -/
theorem reported_calls (I : Type) [Fintype I] (S : Finset V)
    (h : Room (Fintype.card V) (Fintype.card I)) :
    let p := S.card
    let m := (univ \ S).card
    let n := Fintype.card V
    (9*m ≤ p → (total I S 0 : ℚ) ≤ (1960/1000)^n) ∧
    (3*m ≤ p → (total I S 0 : ℚ) ≤ (3951/1000)^n) ∧
    (747*m ≤ 253*p → (total I S 0 : ℚ) ≤ (3998/1000)^n) ∧
    (17*m ≤ 3*p → (total I S 1 : ℚ) ≤ (3841/1000)^n) ∧
    (47*m ≤ 3*p → (total I S 1 : ℚ) ≤ (1968/1000)^n) := by
  dsimp only
  refine ⟨fun hp => ?_,fun hp => ?_,fun hp => ?_,fun hp => ?_,fun hp => ?_⟩
  · apply call_rate I S h (by decide) (b := 1959/1000) (by norm_num) (by norm_num)
    exact fun _ _ _ hs => plain90 (by omega) (by simpa using hs)
  · apply call_rate I S h (by decide) (b := 79/20) (by norm_num) (by norm_num)
    exact fun _ _ _ hs => plain75 (by omega) (by simpa using hs)
  · apply call_rate I S h (by decide) (b := 799/200) (by norm_num) (by norm_num)
    exact fun _ _ _ hs => plain747 hp (by simpa using hs)
  · apply call_rate I S h (by decide) (b := 96/25) (by norm_num) (by norm_num)
    exact fun _ _ hd hs => overlay85 hp hs hd
  · apply call_rate I S h (by decide) (b := 1967/1000) (by norm_num) (by norm_num)
    exact fun _ _ hd hs => overlay94 hp hs hd

end ATSPCore.Stream
