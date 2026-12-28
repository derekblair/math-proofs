import MathProofs.DyadicRank.StoredJetScreen

/-! Exclude characteristic two once for the entire profile. The extra
factor costs at most one bit in the denominator bound. The prime bank
has one slot per requested prime, with no dependence on the site count. -/
noncomputable section
namespace DyadicRank.StoredFast
open Radix
open WordSieve (bound)
variable {n : ℕ}

def oddDivisor (o : Order (Fin n)) (N : Fin n → List (Fin n)) :=
  2*StoredJet.divisor o N

theorem odd_pos (o : Order (Fin n)) (N : Fin n → List (Fin n)) :
    0 < oddDivisor o N :=
  Nat.mul_pos (by decide : 0 < 2) (Sparse.common_pos N (depth o) o.vertices)

def oddBits (D B : ℕ) := Nat.clog 2 (searchLimit (requests B + Nat.clog 2 D))
def oddWide (D B : ℕ) := oddBits D B * requests B + 1
abbrev OddBank (D B : ℕ) := Arena.Word (oddBits D B * requests B)

theorem odd_divisor_bits (o : Order (Fin n)) (N : Fin n → List (Fin n)) :
    Nat.clog 2 (oddDivisor o N) ≤ Route.height n * Sparse.perRow (Fin n) * n + 1 := by
  have h : Nat.clog 2 (StoredJet.divisor o N) ≤ Route.height n * Sparse.perRow (Fin n) * n := by
    simpa only [Arena.length_eq,Arena.depth_eq,StoredJet.divisor] using
      Sparse.common_bits N (depth o) o.vertices
  apply Nat.clog_le_of_le_pow
  rw [oddDivisor,pow_succ']
  exact Nat.mul_le_mul_left 2 ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) h))

theorem odd_bits_le (o : Order (Fin n)) (N : Fin n → List (Fin n)) (M p : ℕ) :
    oddBits (oddDivisor o N) (bound n M p) ≤
      Nat.clog 2 (searchLimit (WordSieve.rounds n M p +
        (Route.height n * Sparse.perRow (Fin n) * n + 1))) := by
  have ht := Nat.succ_le_succ
    (Nat.add_le_add (WordSieve.rounds_le n M p) (odd_divisor_bits o N))
  exact Nat.clog_mono_right 2 (Nat.mul_le_mul (Nat.mul_le_mul_left 8 ht)
    (Nat.succ_le_succ (Nat.clog_mono_right 2 ht)))

theorem odd_fit (σ : PrimeTable.Screening) (D B : ℕ) :
    ∀ q ∈ (σ.run D (requests B)).1, q ≤ 2^oddBits D B := by
  rw [(σ.spec _ _).1]
  intro q hq
  exact (prime_bound D (requests B) q hq).trans (Nat.le_pow_clog (by decide : 1 < 2) _)

theorem odd_screen (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (B : ℕ) :
    let D := oddDivisor o N
    let qs := (σ.run D (requests B)).1
    qs.Pairwise Nat.Coprime ∧ 2*B < qs.prod ∧ qs.prod < 2^oddWide D B ∧
      ∀ q ∈ qs, q.Coprime (StoredJet.divisor o N) ∧ (16 : ZMod q) ≠ 0 := by
  have h := moduli_spec (oddDivisor o N) B (odd_pos o N)
  have ht := PrimeTape.product_bits _ (odd_fit σ (oddDivisor o N) B)
  rw [PrimeTape.Shift.supplied σ _ B (odd_pos o N)] at ht
  dsimp only
  refine ⟨?_,?_,ht,?_⟩
  · rw [(σ.spec _ _).1]; exact h.2.1
  · rw [(σ.spec _ _).1]; exact h.2.2.2
  · rw [(σ.spec _ _).1]
    intro q hq
    obtain ⟨hp,hg⟩ := h.2.2.1 q hq
    rw [oddDivisor,Nat.coprime_mul_iff_right] at hg
    refine ⟨hg.2,?_⟩
    letI : Fact q.Prime := ⟨hp⟩
    have hn : ((2 : ℕ) : ZMod q) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact hp.coprime_iff_not_dvd.mp hg.1
    rw [show (16 : ZMod q) = ((2 : ℕ) : ZMod q)^4 by norm_num]
    exact pow_ne_zero _ hn

end DyadicRank.StoredFast
