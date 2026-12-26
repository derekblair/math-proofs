import MathProofs.ATSPCore.Accounting

/-! Combine the generator counts with the five branch estimates.
The result bounds matching invocations plus recursive word calls. -/
noncomputable section
namespace ATSPCore.Stream
open Finset
open scoped Classical

lemma extras_bound (n a L : ℕ) (hn : 1 ≤ n) :
    extras n a L ≤ (n+a+1)^(17*a*(L+1)) := by
  let b := n+a+1
  have h : 2 ≤ b := by unfold b; omega
  have aa : a*a+1 ≤ b^2 := by unfold b; nlinarith
  have nn : n*n+1 ≤ b^2 := by unfold b; nlinarith
  have row : n*((a+1)*n)+1 ≤ b^3 := by
    have q := Nat.mul_le_mul_right (a+1) nn
    have r := Nat.mul_le_mul_right (b^2) (show a+1 ≤ b by unfold b; omega)
    nlinarith
  calc
    _ ≤ b^a * ((b^2)^a * ((b^2)^a * (b^3)^(a+a*(L+3)))) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.mul_le_mul (Nat.pow_le_pow_left aa _)
        (Nat.mul_le_mul (Nat.pow_le_pow_left nn _) (Nat.pow_le_pow_left row _)))
    _ ≤ b^(17*a*(L+1)) := by
      simp only [← pow_mul,← pow_add]
      apply Nat.pow_le_pow_right (by omega)
      nlinarith

lemma log_factor {m s k : ℕ} (h : m+s ≤ 2^k) :
    visitFactor m s k ≤ 2^((2*k+5)*k) := by
  have pos : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
  have a : m+1 ≤ 2^(k+1) := by rw [pow_succ]; omega
  have b : m+s+1 ≤ 2^(k+1) := by rw [pow_succ]; omega
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have q := Nat.mul_le_mul a b
  rw [pow_add,Nat.mul_comm 2 k,pow_mul]
  rw [pow_succ] at q
  nlinarith

variable {V : Type} [Fintype V]

def total (I : Type) [Fintype I] (S : Finset V) (L : ℕ) :=
  let m := (univ \ S).card
  let h := (L+1)*m
  ∑ d ∈ range (m+1), ∑ s ∈ range (h+1-d), layer I S d s L (levels S L)

def overhead (n m a L : ℕ) :=
  let h := (L+1)*m
  let k := Nat.clog 2 ((L+2)*m)
  (m+1) * (h+1) * (2 * (n+a+1)^(17*a*(L+1)) * 2^((2*k+5)*k))

theorem total_bound (I : Type) [Fintype I] [Nonempty V] (S : Finset V) (L : ℕ) (b : ℚ)
    (pos : 0 ≤ b)
    (bound : ∀ d s, d ≤ (univ \ S).card → d+s ≤ (L+1)*(univ \ S).card →
      branch S.card (univ \ S).card d s ≤ b) :
    (total I S L : ℚ) ≤ b * overhead (Fintype.card V) (univ \ S).card (Fintype.card I) L := by
  let m := (univ \ S).card
  let h := (L+1)*m
  let k := levels S L
  let n := Fintype.card V
  let a := Fintype.card I
  let c := 2 * (n+a+1)^(17*a*(L+1)) * 2^((2*k+5)*k)
  have per (d s : ℕ) (hd : d ≤ m) (hs : d+s ≤ h) :
      (layer I S d s L k : ℚ) ≤ b * c := by
    apply (layer_limit I S d s L k).trans
    have size : m+s ≤ 2^k := by
      have le : (L+2)*m ≤ 2^k := Nat.le_pow_clog (by decide) _
      rw [Nat.succ_mul] at le
      unfold h at hs
      omega
    have le : 2 * extras n a L * visitFactor m s k ≤ c :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (extras_bound _ _ _ Fintype.card_pos)) (log_factor size)
    exact mul_le_mul (bound d s hd hs) (Nat.cast_le.mpr le) (by positivity) pos
  have inner (d) (hd : d ∈ range (m+1)) :
      (∑ s ∈ range (h+1-d), (layer I S d s L k : ℚ)) ≤ (h+1 : ℕ) * (b*c) := by
    apply le_trans (b := ∑ _s ∈ range (h+1-d), b * (c : ℚ))
    · apply sum_le_sum
      intro s hs
      rw [mem_range] at hd hs
      exact per _ _ (by omega) (by omega)
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) (by positivity)
  unfold total
  dsimp only
  push_cast only [Nat.cast_sum]
  apply (sum_le_sum inner).trans_eq
  rw [sum_const,card_range,nsmul_eq_mul]
  change _ = b * (((m+1)*(h+1)*c : ℕ) : ℚ)
  push_cast
  ring

theorem plain_calls (I : Type) [Fintype I] [Nonempty V] (S : Finset V)
    (hp : 2 * (univ \ S).card ≤ S.card) :
    let m := (univ \ S).card
    (total I S 0 : ℚ) ≤ S.card.choose m * (36:ℚ)^m *
      overhead (Fintype.card V) m (Fintype.card I) 0 := by
  apply total_bound _ _ _ _ (by positivity)
  intro d s _ hs
  exact plain hp (by simpa using hs)

theorem overlay_calls (I : Type) [Fintype I] [Nonempty V] (S : Finset V) (L : ℕ)
    (hp : 2*((L+1) * (univ \ S).card) ≤ S.card) {t : ℚ} (ht : 0 < t) :
    let m := (univ \ S).card
    let h := (L+1)*m
    (total I S L : ℚ) ≤ S.card.choose h * (4:ℚ)^(m+h) * (1+t)^h * (1+1/(4*t))^m *
      overhead (Fintype.card V) m (Fintype.card I) L := by
  apply total_bound _ _ _ _ (by positivity)
  exact fun _ _ hd hs => branch_tilt hp hs hd ht

end ATSPCore.Stream
