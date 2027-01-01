import MathProofs.DyadicRank.StoredFastLoopRank
import MathProofs.DyadicRank.StoredFastLoopOrder

/-! Replace the measured peak hypothesis by the rational sibling
bound. No complexity bound on the list operation idxOf is asserted. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot
open Shape
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable (s : Shape) (N : Rows) {r : ℕ}

theorem grid (q : ℕ) [Fact q.Prime] (hr : 1 ≤ r)
    (hn : simple N (List.range s.n)) (hb : Siblings s.n N r)
    (hv : volume N (List.range s.n) ≤ s.e) :
    s.boundedGroups r (groups (generate s.n N (pick q))) ∧
      fee s (generate s.n N (pick q)) ≤
        172 * (r*s.e + (s.n+1)*r^2) * s.logSize^3 := by
  have hg := generated_le q hn hb
  have ha := Nat.le_mul_of_pos_right (s.n+1) (Nat.one_le_pow 2 r hr)
  have he := Nat.le_mul_of_pos_left s.e hr
  have hq := Nat.mul_le_mul_left (r^2) (Nat.le_succ s.n)
  rw [Nat.mul_comm (r^2) (s.n+1)] at hq
  exact ⟨bounded (pick_selects q) hr hg hv, fee_le (Q := r*s.e + (s.n+1)*r^2)
    (pick_selects q) hr hg hv (ha.trans (Nat.le_add_left ..)) (he.trans (Nat.le_add_right ..))
    (Nat.le_add_right ..) (hq.trans (Nat.le_add_left ..))⟩

theorem screened_peak (hr : 1 ≤ r) (hn : simple N (List.range s.n))
    (hb : Siblings s.n N r) : peak s.n N s.screened ≤ r :=
  peak_le hr hn hb (fun _ h => (s.screened_fit h).1)

theorem ranked_bits (o : Order (Fin s.n)) (G : Route.Input s.n)
    (f : Shape.Plan) (b : Bank) {Q k : ℕ}
    (hp : 1 ≤ s.p) (hr : 1 ≤ r) (hn : s.n + 1 ≤ Q) (he : s.e ≤ Q)
    (hc : r*s.e ≤ Q) (hq : r^2*s.n ≤ Q) (hi : k ≤ (s.p + 2)*s.n)
    (hv : Arena.entries G ≤ s.e) (hb : DyadicRank.bounded (Sparse.host G) r (depth o) o.vertices)
    (hcurs : ∀ q ∈ s.screened, s.need f q ≤ words s.n s.e + s.ledger Q) :
    priced s f b (ordered o G) (fun q _ => pick q) k * s.tariff ≤
      ((Shape.factor s.p (5 * ledgerFactor s.p) 172 + pinFactor s.p) *
        (600 * (16 * heapFactor s.p) ^ 7)) * Q * s.logSize ^ (s.p + 10) := by
  exact program_bits s f b _ hp hr hn he hc hq hi ((volume_le o G).trans hv) hcurs
    (fun q hq => (peak_spec s.n (ordered o G) s.screened).2.2 q hq |>.trans
      (screened_peak s _ hr (ordered_simple o G) (ordered_bound o G hb)))

end DyadicRank.StoredBit.FastLoop.Pivot
