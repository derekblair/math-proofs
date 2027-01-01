import MathProofs.DyadicRank.StoredBitWalk
import MathProofs.DyadicRank.StoredBitRounds

/-! Charge the emitter's two parent reads and six writes, the seed
and every reverse visit. No array traffic in the skipped gaps is
included. The capacity premise is about the final cursor, not time. -/
namespace DyadicRank.StoredBit
namespace Heap
open StoredUniform
variable {K : Type} [CommRing K]

omit [CommRing K] in
theorem products_le (rs : List (Record K)) : products rs ≤ rs.length := by
  induction rs with
  | nil => exact le_refl _
  | cons r rs ih =>
    rw [products, List.length_cons]
    cases r.coeff <;> simp only [weight] <;> omega

def traffic (base : ℕ) (v : ℕ → K) (as : List (Op K)) (k : ℕ) :=
  8 * as.length + (backward (emit base v as) as.length k).2

theorem traffic_le (base : ℕ) (v : ℕ → K) (as : List (Op K)) (k : ℕ) :
    traffic base v as k ≤ 1 + 4 * (emit base v as).cursor := by
  have hm := products_le (records base v as)
  rw [record_count] at hm
  rw [traffic, (backward_spec base v as k).2, cursor_eq]
  omega

end Heap

namespace Shape
open Heap

def ledgerFactor (p : ℕ) := (2315 + 2 * (p + 2)) + p.factorial * (10 ^ 7 * (p + 1))

theorem ledger_le (s : Shape) {Q : ℕ} (hn : s.n + 1 ≤ Q) (he : s.e ≤ Q) :
    words s.n s.e + s.ledger Q ≤ ledgerFactor s.p * Q * s.logSize ^ (s.p + 2) := by
  have hL := s.log_min
  have hH := s.data_le.2.2.2
  have h₁ : words s.n s.e + 2308 ≤ 2315 * Q := by unfold words; omega
  have h₂ := Nat.mul_le_mul_left (2 * (s.p + 2)) (show s.n ≤ Q by omega)
  have h₃ := (Nat.add_le_add h₁ h₂).trans
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow (s.p + 2) _ (show 1 ≤ s.logSize by omega)))
  have h₄ := Nat.mul_le_mul_left (s.p.factorial * Q * (10 ^ 7 * (s.p + 1)))
    (Nat.pow_le_pow_left hH (s.p + 2))
  unfold ledger ledgerFactor
  exact le_trans (le_of_eq (by ring)) ((Nat.add_le_add h₃ h₄).trans_eq (by ring))

theorem traffic_bound (s : Shape) {Q : ℕ} (hn : s.n + 1 ≤ Q) (he : s.e ≤ Q)
    {K : Type} [CommRing K] {base : ℕ} {v : ℕ → K} {as : List (Op K)} (k : ℕ)
    (hc : (emit base v as).cursor ≤ words s.n s.e + s.ledger Q) :
    traffic base v as k ≤ (1 + 4 * ledgerFactor s.p) * Q * s.logSize ^ (s.p + 2) := by
  have hl := s.log_min
  have h₀ : 1 ≤ Q * s.logSize ^ (s.p + 2) :=
    Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  refine (traffic_le base v as k).trans ?_
  exact (Nat.add_le_add h₀ (Nat.mul_le_mul_left 4 (hc.trans (s.ledger_le hn he)))).trans_eq
    (by ring)

end Shape
end DyadicRank.StoredBit
