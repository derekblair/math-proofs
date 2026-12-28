import MathProofs.DyadicRank.MomentWidthTransport

/-! Share the host, opening and prime delivery across the filtered
pins. Materialization and reconstruction per pin remain explicit. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Batch (bits)
open Cache.Slots.Deferred.Direct
open MomentGrid (rankScale)

def pinFixed (n A α e r M p : ℕ) :=
  let h := bits n
  let u := bits M
  let j := bits p
  let b := residue h u j
  let t := trials h u p
  let O := openPrice h b (wordCap h (bits e)) (address h α)
  e*r*incidence h (bits e) + (n+1)*rankScale r p *
    (hostPrice h (bits e) (bits r) u j A α + screening h u j p + t*O) +
    sharedPrice b (accumulator h u j p) t

def pinMarginal (n α r M p : ℕ) :=
  let h := bits n
  let u := bits M
  let j := bits p
  let b := residue h u j
  let t := trials h u p
  let C := inputPrice b (address h α) u p + injectPrice h b u α p
  (n+1)*rankScale r p * (t*C) + pinEach b (accumulator h u j p) t

theorem pinFixed_bound (n A α e r M p : ℕ) :
    pinSetup n A α e r M p (WordSieve.rounds n M p) ≤ pinFixed n A α e r M p := by
  have hb := residue_digits n M p
  have ht := rounds_bound n M p
  have ho := opening_bound n hb (arena_digits n e) (ram_digits n α)
  have hf := Nat.add_le_add (host_bound n A α e r M p) (screen_bound n M p)
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (entry_digits n e))
    (Nat.mul_le_mul_left _ (Nat.add_le_add hf (Nat.mul_le_mul ht ho))))
    (common_bound hb (wide_digits n M p) ht)

theorem pinMarginal_bound (n α r M p : ℕ) :
    pinPrice n α r M p (WordSieve.rounds n M p) ≤ pinMarginal n α r M p := by
  have hb := residue_digits n M p
  have ht := rounds_bound n M p
  have hc := Nat.add_le_add (inputs_bound M p hb (ram_digits n α)) (inject_bound n M α p hb)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul ht hc))
    (each_bound hb (wide_digits n M p) ht)

end DyadicRank.MomentWidth
