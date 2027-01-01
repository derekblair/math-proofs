import MathProofs.DyadicRank.StoredBuildDeliveryBudget
import MathProofs.DyadicRank.StoredPhysicalDeliver

/-! Use the cut program directly at every prime. Rewriting the
numbered source at every round is in the physical charge. Pivot
schedules and gate counts remain independent logical bounds. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Batch (bits)
open StoredFast (oddBits oddWide OddBank)
open StoredPhysical (changing changing_good save paid)
open StoredTraffic (Image)
open StoredCover (reply)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p ρ M Q C j l : ℕ} {N : Route.Input n} {u : Bank}

def delivery (o : Order (Fin n)) (N : Route.Input n) (p ρ M L l : ℕ)
    (u : Bank) (d : Bank × Bank × Bank) (r : ℕ) (scratch : Bank)
    (old : OddBank 2 (WordSieve.bound n M p)) (j : ℕ) (a : Bank) :=
  let B := WordSieve.bound n M p
  let b := oddBits 2 B
  let P := family o N p ρ b
  StoredTraffic.odd B r scratch (changing b M L P l u) d old j a

set_option maxHeartbeats 2400000 in
theorem delivery_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i)) (hi : Image l M w u)
    (hr : 1 ≤ ρ) (hp : 3 ≤ p) (hb : bounded (Sparse.host N) ρ (depth o) o.vertices)
    (hQ : n+1 ≤ Q)
    (hl : limit n (Arena.entries N) (depth o) p ρ (oddBits 2 (WordSieve.bound n M p)) ≤ Q*C)
    (d : Bank × Bank × Bank) (hd : StoredSource.ready n p (oddBits 2 (WordSieve.bound n M p)) (Q*C) d)
    (r : ℕ) (scratch : Bank) (hs : r+(2+p)*n*oddWide 2 (WordSieve.bound n M p) ≤ scratch.size)
    (old : OddBank 2 (WordSieve.bound n M p)) (a : Bank)
    (ha : j+(2+p)*n*(bits (WordSieve.bound n M p)+1) ≤ a.size) :
    let B := WordSieve.bound n M p
    let z := delivery o N p ρ M (Q*C) l u d r scratch old j a
    reply N M w j a z ∧ z.2 + paid n p B ≤ StoredPhysical.charge n M p Q C j l r (save n p (Q*C)) ∧
      Scheduled PrimeTable.direct B o N p ρ := by
  let B := WordSieve.bound n M p
  let b := oddBits 2 B
  let P := family o N p ρ b
  have hv (q : Radix.PrimeTape.Entry) (hq : q.val ≤ 2^b) :
      StoredPhysical.Valid N (Q*C) q.val (P q) := by
    obtain ⟨he,hs',hx,hy⟩ := ready o hn hr hp hb q hq
    exact ⟨he,hs',hx.trans hl,hy.trans hl⟩
  obtain ⟨hz,ht⟩ := StoredPhysical.deliver (ok := StoredSource.ready n p b (Q*C)) o hn w hm hw
    C l (save n p (Q*C)) ((Nat.le_succ n).trans hQ) (changing b M (Q*C) P l u) d hd
    (fun q hq _ => changing_good (N := N) (P := P) (L := Q*C) w hw hi q hq (hv q hq))
    r scratch hs old a ha
  exact ⟨hz,ht,scheduled PrimeTable.direct B o hn hr hp hb⟩

end DyadicRank.StoredBuild
