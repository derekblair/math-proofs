import MathProofs.DyadicRank.SchurWords
import MathProofs.DyadicRank.Rank48

/-! Pair two dyadic elimination levels to match a radix-four multiplier. -/
namespace DyadicRank.Rank48
open SevenWords SevenProduct
open Bits (productCost)

def kernel (b p : ℕ) (T : Tables) : Kernel := fun _ => square b p T

theorem analyze48_ok {p b : ℕ} [Fact p.Prime] (hp : p ≤ 2^b) (hn : (16:ZMod p) ≠ 0)
    (m : ℕ) (W : Sq (ZMod p) (2^m)) (h : admissible m W) :
    analyzeWith (kernel b p (tables p)) b p m (words W) =
      (W.det.val,W.rank,words W.adjugate) :=
  analyzeWith_ok _ (fun _ => square_ok hp hn) hp m W h

def layer (b m : ℕ) :=
  7*budget b (Nat.clog 4 (2^m)) + (4*(2^m)^2+1)*price b

def elimination (b : ℕ) : ℕ → ℕ
  | 0 => 2*b*productCost b
  | m+1 => 2*elimination b m + layer b m

theorem layer_le (b m j : ℕ) (h : m ≤ 2*j) :
    layer b m ≤ 516*48^j*price b := by
  have hd : (2:ℕ)^m ≤ 4^j := by
    rw [show (4:ℕ) = 2^2 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) h
  have hc := Nat.clog_le_of_le_pow hd
  have ht := budget_exact b (Nat.clog 4 (2^m))
  have hu : budget b (Nat.clog 4 (2^m)) ≤ 48^j*(73*price b) := by
    apply le_trans (Nat.le.intro ht)
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hc) (by unfold price; omega)
  have hs : ((2:ℕ)^m)^2 ≤ 48^j := by
    apply le_trans (Nat.pow_le_pow_left hd 2)
    rw [← pow_mul,mul_comm j,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hz : 1 ≤ (48:ℕ)^j := by exact Nat.succ_le_of_lt (by positivity)
  have hv := Nat.mul_le_mul_right (price b) (show 4*(2^m)^2+1 ≤ 5*48^j by omega)
  unfold layer
  linarith

theorem even_le (b j : ℕ) :
    elimination b (2*j) ≤ (2*b+600)*48^j*price b := by
  induction j with
  | zero =>
    simp only [elimination,pow_zero,mul_one]
    unfold price
    gcongr <;> omega
  | succ j ih =>
    have h := layer_le b (2*j) j le_rfl
    have k := layer_le b (2*j+1) (j+1) (by omega)
    rw [show 2*(j+1) = 2*j+1+1 by omega,elimination,elimination,pow_succ]
    rw [pow_succ] at k
    linarith [Nat.zero_le (b*48^j*price b),Nat.zero_le (48^j*price b)]

theorem elimination_le (b m : ℕ) :
    elimination b m ≤ (4*b+1716)*48^(m/2)*price b := by
  have h := even_le b (m/2)
  rcases show m = 2*(m/2) ∨ m = 2*(m/2)+1 by omega with he|he
  · rw [he] at h ⊢
    simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h ⊢
    exact h.trans (by gcongr <;> omega)
  · have k := layer_le b (2*(m/2)) (m/2) le_rfl
    conv => lhs; rw [he,elimination]
    linarith

def analysisCost (b m : ℕ) :=
  2*elimination b m + b + 2*(b+1) + 2*(2^m)^2*productCost b

theorem analysisCost_le (b m : ℕ) :
    analysisCost b m ≤ (8*b+3442)*48^(m/2)*price b := by
  have hs : (2^m)^2 ≤ 4*48^(m/2) := by
    rw [← pow_mul,mul_comm m 2,pow_mul,show (2:ℕ)^2 = 4 by decide]
    calc
      _ ≤ (4:ℕ)^(2*(m/2)+1) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by
        rw [pow_succ,mul_comm,pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  have ht : 1 ≤ (48:ℕ)^(m/2) := by exact Nat.succ_le_of_lt (by positivity)
  have hp : productCost b ≤ price b := by unfold price; omega
  have hq : b + 2*(b+1) ≤ 2*48^(m/2)*price b := by
    exact le_trans (show b+2*(b+1) ≤ 2*1*price b by unfold price; omega) (by gcongr)
  unfold analysisCost
  linarith [elimination_le b m,Nat.mul_le_mul hs hp]

end DyadicRank.Rank48
