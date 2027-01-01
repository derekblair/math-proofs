import MathProofs.DyadicRank.StoredNetSchedule
import MathProofs.DyadicRank.StoredPadOutput

/-! Signed recovery with a specified program generator. The bank
and preparation accounts have distinct units. The latter includes
the new address calculation but excludes general control and layout. -/
noncomputable section
namespace DyadicRank.StoredNet
open Batch (bits)
open MomentLocal (quota)
open StoredFast (oddBits oddWide OddBank)
open StoredPhysical (changing save paid)
open StoredTraffic (Image)
open StoredCover (reply)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p ρ M j l : ℕ} {N : Route.Input n} {u : Bank}

set_option maxHeartbeats 2400000 in
theorem deliver (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i)) (hi : Image l M w u)
    (hr : 1 ≤ ρ) (hp : 3 ≤ p) (hb : bounded (Sparse.host N) ρ (depth o) o.vertices)
    (x y z : ℕ) :
    let B := WordSieve.bound n M p
    let b := oddBits 2 B
    let Q := quota n (Arena.entries N) ρ p
    let C := coefficient n p b
    ∀ (d : Bank × Bank × Bank), StoredSource.ready n p b (Q*C) d →
    ∀ (r : ℕ) (scratch : Bank), r+(2+p)*n*oddWide 2 B ≤ scratch.size →
    ∀ (prev : OddBank 2 B) (a : Bank), j+(2+p)*n*(bits B+1) ≤ a.size →
      let P := family o N p b
      let ans := StoredTraffic.odd B r scratch (changing b M (Q*C) P l u) d prev j a
      reply N M w j a ans ∧
      ans.2 + paid n p B ≤ StoredPhysical.charge n M p Q C j l r (save n p (Q*C)) ∧
      bill PrimeTable.direct B o N p x y z ≤
        reserve n (Arena.entries N) (depth o) p Q B x y z := by
  let B := WordSieve.bound n M p
  let b := oddBits 2 B
  dsimp only
  intro d hd r scratch hs prev a ha
  rw [family_eq]
  obtain ⟨hv,ht⟩ := StoredPad.deliver o hn w hm hw hi hr hp hb
    (supplies (n+n) b hr hp) d hd r scratch hs prev a ha
  exact ⟨hv,ht,bill_bound PrimeTable.direct B o hn hr hp hb x y z⟩

end DyadicRank.StoredNet
