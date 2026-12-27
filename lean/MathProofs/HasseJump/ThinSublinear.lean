import MathProofs.HasseJump.ThinBlocks
import MathProofs.HasseJump.SixCycleExponent

/-! # Two sublinear exponents in the original number of variables

The solver pays for q log q on a little-oh scale. Generating all
profiles pays for a log q even at full scale. Here q = 3·4^b and
a+1 = 3·2^b, where b is the first sufficient block length.
-/

namespace HasseJump.Thin.SAT

def Sublinear (e : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ n ≥ N, e n * d ≤ n

theorem Sublinear.add_mul {e h : ℕ → ℕ} (he : Sublinear e) (hh : Sublinear h) (r : ℕ) :
    Sublinear fun n => e n + h n * r := by
  intro d
  obtain ⟨k,hk⟩ := he (2*d)
  obtain ⟨l,hl⟩ := hh (2*r*d)
  refine ⟨max k l,fun n hn => ?_⟩
  have u := hk n ((le_max_left _ _).trans hn)
  have v := hl n ((le_max_right _ _).trans hn)
  nlinarith only [u,v]

theorem bits_lt_power (n : ℕ) : bits n < 2^bits n := Nat.lt_two_pow_self

theorem bits_le_width (n : ℕ) : bits n ≤ width n := by
  have h : 2^bits n ≤ groups n := Nat.pow_le_pow_left (by decide : 2 ≤ 4) _
  have := bits_lt_power n
  rw [width]
  omega

theorem base_bound (n : ℕ) : width n+2 ≤ 2^(4*bits n) := by
  have pos := bits_pos n
  have ge : 4^1 ≤ (4 : ℕ)^bits n := Nat.pow_le_pow_right (by decide) pos
  calc
    width n+2 ≤ 4^(bits n+1) := by rw [width,groups,pow_succ]; omega
    _ = (2 : ℕ)^(2*(bits n+1)) := by rw [pow_mul] <;> rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem scale_bound {n : ℕ} (hn : 1 ≤ n) :
    Nat.log 2 (width n+2) * (width n+1) ≤ 256*n := by
  have log : Nat.log 2 (width n+2) ≤ 4*bits n := by
    by_contra! gt
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) gt).not_ge
      ((Nat.pow_log_le_self 2 (by omega : width n+2 ≠ 0)).trans (base_bound n))
  have one : 1 ≤ groups n := Nat.one_le_pow _ _ (by decide)
  have cap : bits n * groups n ≤ 8*(n+1) := capacity_bound n
  calc
    _ ≤ 4*bits n * (4*groups n) :=
      Nat.mul_le_mul log (by rw [width]; omega)
    _ ≤ 256*n := by nlinarith only [cap,hn]

theorem solver_sublinear {e : ℕ → ℕ} (he : SixCycle.SmallExponent e) :
    Sublinear (fun n => e (width n)) := by
  intro d
  obtain ⟨k,hk⟩ := he (256*d)
  refine ⟨capacity k + 1,fun n hn => ?_⟩
  have large := (bits_large (show capacity k ≤ n by omega)).le.trans (bits_le_width n)
  have bound := (hk (width n) large).trans (scale_bound (by omega : 1 ≤ n))
  nlinarith only [bound]

def profileBits (n : ℕ) := 4 * bits n * (3 * 2^bits n)

theorem calls_bound (n : ℕ) : calls n ≤ 2^profileBits n := by
  unfold calls profileBits
  rw [pow_mul]
  have le : letters n ≤ 3*2^bits n := Nat.sub_le _ _
  exact (Nat.pow_le_pow_right (Nat.succ_pos (width n)) le).trans
    (Nat.pow_le_pow_left ((Nat.le_succ _).trans (base_bound n)) _)

theorem profile_sublinear : Sublinear profileBits := by
  intro d
  refine ⟨capacity (192*d)+1,fun n hn => ?_⟩
  have big : 192*d ≤ 2^bits n :=
    ((bits_large (show capacity (192*d) ≤ n by omega)).trans (bits_lt_power n)).le
  have cap : bits n * (2^bits n * 2^bits n) ≤ 16*n := by
    have eq : (2 : ℕ)^bits n * 2^bits n = 4^bits n := by rw [← mul_pow] <;> rfl
    rw [eq]
    have h := capacity_bound n
    unfold capacity at h
    omega
  have grow := Nat.mul_le_mul_left (bits n * 2^bits n) big
  unfold profileBits
  nlinarith only [grow,cap]

end HasseJump.Thin.SAT
