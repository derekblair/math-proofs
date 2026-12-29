import MathProofs.DyadicRank.StoredPhysicalSource
import MathProofs.DyadicRank.StoredChainRank

/-! Read each packed CRT result through its slot port. No assumption
about an ordering of the intermediate file type enters the price. -/
noncomputable section
namespace DyadicRank.StoredPhysical
open Radix
open Batch (bits)
open StoredJet (Site Program Family)
open StoredFast (oddBits oddWide OddBank)
open StoredTraffic (Image premium rebate)
open StoredCover (reply)
open StoredBias (credit)
open WordSieve (bound)
open Sieve.Pinned (Rows entry tape_entry_bound walks)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p M Q j l C ρ : ℕ} {N : Route.Input n} {u : Bank}

def charge (n M p Q C j l r f : ℕ) :=
  let B := bound n M p
  let t := requests B
  StoredCover.base n M p Q C j + extra l n M p (oddBits 2 B) (Q*C) t f +
    premium r n p (oddWide 2 B) t

def paid (n p B : ℕ) := credit B n p + rebate n p (oddWide 2 B) (requests B)

set_option maxHeartbeats 2400000 in
theorem deliver {W : Type} {ok : W → Prop} (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i))
    (C l f : ℕ) (hQ : n ≤ Q) (g : Joint.Feed (Site n p) W) (v : W) (hv : ok v)
    (hg : ∀ q : PrimeTape.Entry, q.val ≤ 2^oddBits 2 (bound n M p) →
      (16 : ZMod q.val) ≠ 0 → Joint.Good ok g (fun i => entry N w i.1 i.2)
        (overhead l n M p (oddBits 2 (bound n M p)) (Q*C) f)
        (query l n M p (oddBits 2 (bound n M p)) (Q*C)) q)
    (r : ℕ) (scratch : Bank) (hs : r+(2+p)*n*oddWide 2 (bound n M p) ≤ scratch.size)
    (old : OddBank 2 (bound n M p)) (a : Bank)
    (ha : j+(2+p)*n*(bits (bound n M p)+1) ≤ a.size) :
    let B := bound n M p
    let z := StoredTraffic.odd B r scratch g v old j a
    reply N M w j a z ∧ z.2 + paid n p B ≤ charge n M p Q C j l r f := by
  obtain ⟨hz,hi,ht⟩ := StoredTraffic.odd_spec (ok := ok) (f := g)
    (z := fun i => entry N w i.1 i.2) hs hv (tape_entry_bound o N hn w hm hw) hg old ha
  refine ⟨⟨hz,fun i => ?_⟩,?_⟩
  · rw [StoredBias.read_eq]
    exact Prod.ext (hi i) rfl
  · rw [paid,← Nat.add_assoc]
    exact ht.trans (Nat.add_le_add_right (budget M p l j C f hQ) _)

end DyadicRank.StoredPhysical
