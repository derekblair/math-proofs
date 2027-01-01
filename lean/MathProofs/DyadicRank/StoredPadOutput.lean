import MathProofs.DyadicRank.StoredPadFamily
import MathProofs.DyadicRank.StoredPhysicalDeliver

/-! All calls use the original signed radius and field schedule.
Only the supplied tape sees the doubled host. -/
noncomputable section
namespace DyadicRank.StoredPad
open Batch (bits)
open MomentLocal (quota quota_base)
open StoredFast (oddBits oddWide OddBank)
open StoredPhysical (changing changing_good save paid)
open StoredTraffic (Image)
open StoredCover (reply)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p ρ M j l H : ℕ} {N : Route.Input n} {u : Bank}

set_option maxHeartbeats 2400000 in
theorem deliver (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i)) (hi : Image l M w u)
    (hr : 1 ≤ ρ) (hp : 3 ≤ p) (hb : bounded (Sparse.host N) ρ (depth o) o.vertices)
    {F : Builder (n+n) p} (hf : Supplies F ρ H (oddBits 2 (WordSieve.bound n M p))) :
    let B := WordSieve.bound n M p
    let b := oddBits 2 B
    let Q := quota n (Arena.entries N) ρ p
    let C := coefficient p H
    ∀ (d : Bank × Bank × Bank), StoredSource.ready n p b (Q*C) d →
    ∀ (r : ℕ) (scratch : Bank), r+(2+p)*n*oddWide 2 B ≤ scratch.size →
    ∀ (prev : OddBank 2 B) (a : Bank), j+(2+p)*n*(bits B+1) ≤ a.size →
      let P := family o N F
      let ans := StoredTraffic.odd B r scratch (changing b M (Q*C) P l u) d prev j a
      reply N M w j a ans ∧
        ans.2 + paid n p B ≤ StoredPhysical.charge n M p Q C j l r (save n p (Q*C)) := by
  let B := WordSieve.bound n M p
  let b := oddBits 2 B
  let Q := quota n (Arena.entries N) ρ p
  let C := coefficient p H
  let P := family o N F
  have hQ : n ≤ Q := (Nat.le_succ n).trans (quota_base n (Arena.entries N) hr hp).1
  dsimp only
  intro d hd r scratch hs prev a ha
  exact StoredPhysical.deliver (ok := StoredSource.ready n p b (Q*C)) o hn w hm hw
    C l (save n p (Q*C)) hQ (changing b M (Q*C) P l u) d hd
    (fun q hq ho => changing_good (N := N) (P := P) (L := Q*C) w hw hi q hq
      (family_valid o hn hr hp hb hf q hq ho)) r scratch hs prev a ha

end DyadicRank.StoredPad
