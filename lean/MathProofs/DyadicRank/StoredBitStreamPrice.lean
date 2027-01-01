import MathProofs.DyadicRank.StoredBitStream
import MathProofs.DyadicRank.StoredBitGrouped

/-! Price every allocated literal and both record passes. Reserve
two field operations for evaluation and four for the two increments.
Access to a skipped array is outside this count. -/
namespace DyadicRank.StoredBit
namespace Stream
variable {K : Type}

def forward : Code K → ℕ
  | [] => 0
  | .leaf _ _ :: t => 2 + forward t
  | .gate _ :: t => 8 + forward t

def price (t : Code K) :=
  forward t + reverseAccesses (records t) + 6 * (records t).length

theorem price_le (t : Code K) : price t ≤ 5 * cursor t := by
  unfold price
  induction t with
  | nil => simp [cursor, forward, records, reverseAccesses]
  | cons u t ih =>
    cases u with
    | leaf g z => simp only [forward, records, cursor, dst]; omega
    | gate a =>
      have h : access a.coeff ≤ 11 := by cases a.coeff <;> simp [access]
      simp only [forward, records, List.length_cons, cursor, dst, reverseAccesses, recOf]
      omega

end Stream

namespace Shape

theorem transfer_le (s : Shape) : s.machine.word * transfer s.machine ≤ s.tariff := by
  have h : s.machine.word * transfer s.machine ≤ select s.machine s.machine.word :=
    Nat.mul_le_mul_right _ (by omega)
  unfold tariff add
  omega

theorem stream_budget (s : Shape) (code : (q : ℕ) → Stream.Code (ZMod q))
    (f : ℕ → List ℕ → Groups) {Q r : ℕ} (hp : 1 ≤ s.p)
    (hn : s.n + 1 ≤ Q) (he : s.e ≤ Q) (hr : r * s.e ≤ Q) (hs : r ^ 2 * s.n ≤ Q)
    (hc : ∀ q ∈ s.screened, Stream.cursor (code q) ≤ words s.n s.e + s.ledger Q)
    (hf : ∀ q ∈ s.screened, ∀ a : List ℕ, a.length = s.p → restricted a →
      s.boundedGroups r (f q a)) :
    s.budget (fun q => Stream.price (code q)) (fun q a => s.grouped (f q a)) ≤
      factor s.p (5 * ledgerFactor s.p) 9 * Q * s.logSize ^ (s.p + 3) := by
  refine s.budget_le _ _ hp (by omega) ?_ ?_
  · intro q hq
    exact (Stream.price_le _).trans ((Nat.mul_le_mul_left 5
      ((hc q hq).trans (s.ledger_le hn he))).trans_eq (by ring))
  · intro q hq a ha hu
    have hL := s.log_min
    exact (s.grouped_le hn he hr hs (hf q hq a ha hu)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))

end Shape
end DyadicRank.StoredBit
