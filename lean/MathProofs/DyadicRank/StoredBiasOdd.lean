import MathProofs.DyadicRank.StoredBiasDelivery
import MathProofs.DyadicRank.StoredFastScreen

/-! A packed output for any feed working at all odd primes of the
prescribed size. Include the cost returned by direct screening. -/
noncomputable section
namespace DyadicRank.StoredBias
open Radix
open Batch (bits)
open StoredFast (oddBits oddWide OddBank odd_pos odd_fit odd_screen)
open StoredJet (Site)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {W : Type} {n p B H C j : ℕ}
  {f : Joint.Feed (Site n p) W} {w : W} {ok : W → Prop} {z : Site n p → ℤ} {a : Bank}

def odd (B : ℕ) (f : Joint.Feed (Site n p) W) (w : W)
    (old : OddBank 2 B) (j : ℕ) (a : Bank) :=
  let σ := PrimeTable.direct
  let u := deliver (oddWide 2 B) B f w (certified σ 2 B odd_pos) (odd_fit σ 2 B)
    (PrimeTape.Shift.supplied σ 2 B odd_pos) old j a
  (u.1,(σ.run 2 (requests B)).2+u.2)

def credit (B n p : ℕ) := (2+p)*n*(oddWide 2 B-(bits B+1))

theorem odd_spec (hw : ok w) (hz : ∀ i, |z i| ≤ (B : ℤ))
    (hf : ∀ q : PrimeTape.Entry, q.val ≤ 2^oddBits 2 B → (16 : ZMod q.val) ≠ 0 →
      Joint.Good ok f z H C q)
    (old : OddBank 2 B) (ha : j+(2+p)*n*(bits B+1) ≤ a.size) :
    let s := (2+p)*n
    let t := requests B
    let u := odd B f w old j a
    Window j (j+s*(bits B+1)) a u.1 ∧
      (∀ i : Site n p, answer j (bits B) u.1 i = z i) ∧
      u.2 + credit B n p ≤ (PrimeTable.direct.run 2 t).2 +
        Joint.limit (oddBits 2 B) (oddWide 2 B) t H C s + bits B + s*price j n p (bits B) := by
  let σ := PrimeTable.direct
  obtain ⟨hc,hs,hk,hg⟩ := odd_screen σ B
  have hb := odd_fit σ 2 B
  obtain ⟨hu,hi,ht⟩ := deliver_spec (f := f) (H := H) (C := C) hw hz hc hs hk
    (certified σ 2 B odd_pos) hb (PrimeTape.Shift.supplied σ 2 B odd_pos)
    (fun q hq hp => hf ⟨q,hp⟩ (hb q hq) (hg q hq)) old ha
  refine ⟨hu,hi,?_⟩
  dsimp only [odd,credit]
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left ht _).trans_eq (by simp only [Nat.add_assoc])

end DyadicRank.StoredBias
