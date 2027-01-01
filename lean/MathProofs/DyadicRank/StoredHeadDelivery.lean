import MathProofs.DyadicRank.StoredHeadGeneration
import MathProofs.DyadicRank.StoredWordDelivery

/-! The signed caller takes the same weights and output banks as
before and one extra dirty slice for the terminated candidate rows. -/
noncomputable section
namespace DyadicRank.StoredHead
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
    (work : Bank) (hwork : room n (Arena.entries N) ≤ work.size) (z : ℕ) :
    let B := WordSieve.bound n M p
    let b := oddBits 2 B
    let Q := quota n (Arena.entries N) ρ p
    let C := StoredNet.coefficient n p b
    ∀ (d : Bank × Bank × Bank), StoredSource.ready n p b (Q*C) d →
    ∀ (r : ℕ) (scratch : Bank), r+(2+p)*n*oddWide 2 B ≤ scratch.size →
    ∀ (prev : OddBank 2 B) (a : Bank), j+(2+p)*n*(bits B+1) ≤ a.size →
      let P := StoredPad.family o N (builder (n+n) p b work)
      let ans := StoredTraffic.odd B r scratch (changing b M (Q*C) P l u) d prev j a
      reply N M w j a ans ∧
      ans.2 + paid n p B ≤ StoredPhysical.charge n M p Q C j l r (save n p (Q*C)) ∧
      generation PrimeTable.direct B o N p z work ≤
        budget n (Arena.entries N) (depth o) p Q B z := by
  let B := WordSieve.bound n M p
  let b := oddBits 2 B
  dsimp only
  intro d hd r scratch hs prev a ha
  rw [family_eq hwork o p b]
  obtain ⟨hv,ht,_⟩ := StoredStream.deliver o hn w hm hw hi hr hp hb z d hd r scratch hs prev a ha
  exact ⟨hv,ht,generation_bound PrimeTable.direct B o hn hr hp hb hwork z⟩

end DyadicRank.StoredHead
