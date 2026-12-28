import MathProofs.DyadicRank.StoredJetScreen

/-! The choice of primes needs only the answer radius. Each
binary cut can be factored directly in the evaluation field. -/
noncomputable section
namespace DyadicRank.StoredFast
open Radix
open WordSieve (bound)

theorem odd_pos : 0 < (2 : ℕ) := by decide

def oddBits (D B : ℕ) := Nat.clog 2 (searchLimit (requests B + Nat.clog 2 D))
def oddWide (D B : ℕ) := oddBits D B * requests B + 1
abbrev OddBank (D B : ℕ) := Arena.Word (oddBits D B * requests B)

theorem odd_bits_le (n M p : ℕ) :
    oddBits 2 (bound n M p) ≤ Nat.clog 2 (searchLimit (WordSieve.rounds n M p + 1)) := by
  unfold oddBits
  rw [show Nat.clog 2 2 = 1 by decide]
  have ht := Nat.succ_le_succ (Nat.succ_le_succ (WordSieve.rounds_le n M p))
  exact Nat.clog_mono_right 2 (Nat.mul_le_mul (Nat.mul_le_mul_left 8 ht)
    (Nat.succ_le_succ (Nat.clog_mono_right 2 ht)))

theorem odd_fit (σ : PrimeTable.Screening) (D B : ℕ) :
    ∀ q ∈ (σ.run D (requests B)).1, q ≤ 2^oddBits D B := by
  rw [(σ.spec _ _).1]
  intro q hq
  exact (prime_bound D (requests B) q hq).trans (Nat.le_pow_clog (by decide : 1 < 2) _)

theorem odd_screen (σ : PrimeTable.Screening) (B : ℕ) :
    let qs := (σ.run 2 (requests B)).1
    qs.Pairwise Nat.Coprime ∧ 2*B < qs.prod ∧ qs.prod < 2^oddWide 2 B ∧
      ∀ q ∈ qs, (16 : ZMod q) ≠ 0 := by
  have h := moduli_spec 2 B odd_pos
  have ht := PrimeTape.product_bits _ (odd_fit σ 2 B)
  rw [PrimeTape.Shift.supplied σ _ B odd_pos] at ht
  dsimp only
  refine ⟨?_,?_,ht,?_⟩
  · rw [(σ.spec _ _).1]; exact h.2.1
  · rw [(σ.spec _ _).1]; exact h.2.2.2
  · rw [(σ.spec _ _).1]
    intro q hq
    obtain ⟨hp,hg⟩ := h.2.2.1 q hq
    letI : Fact q.Prime := ⟨hp⟩
    have hn : ((2 : ℕ) : ZMod q) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact hp.coprime_iff_not_dvd.mp hg
    rw [show (16 : ZMod q) = ((2 : ℕ) : ZMod q)^4 by norm_num]
    exact pow_ne_zero _ hn

end DyadicRank.StoredFast
