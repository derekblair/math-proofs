import MathProofs.DyadicRank.StoredFastLoopPivot
import MathProofs.DyadicRank.StoredFastLoopBudget

/-! Insert the modular selector in both trees. The charge of one
traversal can be bounded in terms of its own measured peak, without
supplying a rank or a grid of batches. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot

def decidePool (q : ℕ) (xs keys : List ℕ) :=
  scan q xs (columns xs.length keys) (identity xs.length) xs

def pick (q : ℕ) : Pick := fun _ xs keys => (decidePool q xs keys).kept

theorem pick_selects (q : ℕ) : selects (pick q) := by
  intro t xs keys
  exact (scan_spec q xs (columns xs.length keys) (identity xs.length) xs).1

theorem pick_meter (q : ℕ) (xs keys : List ℕ) :
    let a := xs.length
    let m := keys.length
    let c := (columns a keys).length
    let z := decidePool q xs keys
    transferCount a m (2*a) m (moves (Batch.bits m) 1 m) c (m+c) z.tests z.kept.length ≤
      meter a m := by
  obtain ⟨⟨rest,hperm⟩,ht⟩ := scan_spec q xs (columns xs.length keys) (identity xs.length) xs
  have he := hperm.length_eq
  rw [List.length_append] at he
  exact transfer_le (le_refl _) (le_refl _) (le_refl _) (columns_le ..) (le_refl _) ht
    ((Nat.le_add_right _ rest.length).trans_eq he)

def observed (n q : ℕ) (N : Rows) := max 1 (generate n N (pick q)).peak

theorem measured (s : Shape) (N : Rows) (q : ℕ)
    (hv : volume N (List.range s.n) ≤ s.e) :
    let r := observed s.n q N
    s.boundedGroups r (groups (generate s.n N (pick q))) ∧
      fee s (generate s.n N (pick q)) ≤
        172 * (r*s.e + (s.n+1)*r^2) * s.logSize^3 := by
  let r := observed s.n q N
  have hr : 1 ≤ r := le_max_left ..
  have hp : (generate s.n N (pick q)).peak ≤ r := le_max_right ..
  have hn := Nat.le_mul_of_pos_right (s.n+1) (Nat.one_le_pow 2 r hr)
  have he := Nat.le_mul_of_pos_left s.e hr
  have hq := Nat.mul_le_mul_left (r^2) (Nat.le_succ s.n)
  rw [Nat.mul_comm (r^2) (s.n+1)] at hq
  exact ⟨bounded (pick_selects q) hr hp hv, fee_le (Q := r*s.e + (s.n+1)*r^2)
    (pick_selects q) hr hp hv (hn.trans (Nat.le_add_left ..)) (he.trans (Nat.le_add_right ..))
    (Nat.le_add_right ..) (hq.trans (Nat.le_add_left ..))⟩

open Shape
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)

/-- In the full charge the remaining size conditions on the compiler
are its cursor and the observed selection peak at each screened prime. -/
theorem program_bits (s : Shape) (f : Shape.Plan) (b : Bank) (N : Rows) {Q r n : ℕ}
    (hp : 1 ≤ s.p) (hr : 1 ≤ r) (hn : s.n + 1 ≤ Q) (he : s.e ≤ Q)
    (hc : r*s.e ≤ Q) (hq : r^2*s.n ≤ Q) (hi : n ≤ (s.p + 2)*s.n)
    (hv : volume N (List.range s.n) ≤ s.e)
    (hcurs : ∀ q ∈ s.screened, s.need f q ≤ words s.n s.e + s.ledger Q)
    (hm : ∀ q ∈ s.screened, observed s.n q N ≤ r) :
    priced s f b N (fun q _ => pick q) n * s.tariff ≤
      ((factor s.p (5 * ledgerFactor s.p) 172 + pinFactor s.p) *
        (600 * (16 * heapFactor s.p) ^ 7)) * Q * s.logSize ^ (s.p + 10) :=
  priced_bits s f b N _ hp hr hn he hc hq hi hv hcurs
    (fun q h _ _ _ => ⟨pick_selects q, (le_max_right 1 _).trans (hm q h)⟩)

end DyadicRank.StoredBit.FastLoop.Pivot
