import MathProofs.DyadicRank.StoredBankPanel
import MathProofs.DyadicRank.StoredHeadSpace

/-! Use one row slice for each candidate pool. The supplied bank
may contain arbitrary old data. Its exterior is preserved by laying
the rows, after which the cursor pass only reads this slice. -/
noncomputable section
namespace DyadicRank.StoredBank
open Batch (bits lt_two_pow)
open StoredHead (cells capacity)
open StoredPivot (order active scanFee)
open StoredStream (sorted packet clean)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I : Type} [LinearOrder I] [Fintype I] {n H : ℕ} {d : Bank}

def stage (H : ℕ) (d : Bank) (L : I → List (Fin n)) :=
  let r := StoredHead.lay L (order I) (addr H 0) d
  let a := StoredHead.staged n r.1 r.2.1
  (a.1,r.1,r.2.2+a.2)

theorem stage_spec (q : ℕ) [Fact q.Prime] (R : I → Finset (Fin n))
    (hi : Fintype.card I ≤ n)
    (hd : 0+cells (sorted R) (order I)*bits n ≤ d.size)
    (ha : 0+cells (sorted R) (order I)*bits n < 2^H) :
    let z := stage H d (sorted R)
    z.1 = ((active R).sort (· ≤ ·)).map (packet R) ∧
      Window 0 (0+cells (sorted R) (order I)*bits n) d z.2.1 ∧
      z.2.2 ≤ scanFee (ZMod q) R * StoredHead.rate H n := by
  obtain ⟨hw,hp,hc⟩ := StoredHead.lay_spec (sorted R) (order I) hd ha
  obtain ⟨he,ht⟩ := StoredHead.staged_spec q R hi (fun i => hp i (by simp [order]))
  refine ⟨he,hw,?_⟩
  rw [StoredHead.rate,Nat.mul_add]
  exact Nat.add_le_add (hc.trans_le (Nat.mul_le_mul_right _
    ((StoredHead.cells_le R).trans (StoredHead.slots_le q R)))) ht

def heads (H : ℕ) (d : Bank) (L : I → List (Fin n)) : Feed I n :=
  fun t =>
    let a := stage H d (fun i : t => L i.val)
    (a.1,a.2.2)

theorem heads_spec (q : ℕ) [Fact q.Prime] {N : Route.Input n}
    (hd : capacity N ≤ d.size) (l u : Finset (Fin n)) :
    Supplies q (StoredHead.rate (bits (capacity N)) n) (Sparse.support N l u)
      (heads (bits (capacity N)) d (sorted (Sparse.support N l u))) := by
  intro t
  have hi : Fintype.card t ≤ n := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ t).trans ((Fintype.card_coe l).le.trans
      ((Finset.card_le_univ l).trans (Fintype.card_fin n).le))
  have hc := StoredHead.pool_space N l u t
  obtain ⟨he,_,ht⟩ := stage_spec q (fun i : t => Sparse.support N l u i.val)
    hi (hc.trans hd) (hc.trans_lt (lt_two_pow _))
  exact ⟨he,ht⟩

end DyadicRank.StoredBank
