import MathProofs.DyadicRank.StoredIssueFeed
import MathProofs.DyadicRank.StoredPhysicalDeliver

/-! The signed caller threads the generator workspace through the
same prime loop as the source, register and frame banks. The charge
contains the actual opening fees from this loop. -/
noncomputable section
namespace DyadicRank.StoredIssue
open Batch (bits)
open StoredFast (oddBits oddWide OddBank)
open StoredPhysical (save paid)
open StoredTraffic (Image)
open StoredCover (reply)
open WordSieve (bound)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p M Q j l G : ℕ} {N : Route.Input n} {u : Bank}

set_option maxHeartbeats 2400000 in
theorem deliver {W : Type} {ok : W → Prop} (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i)) (hi : Image l M w u)
    (C : ℕ) (hQ : n ≤ Q) {F : Generator n p W}
    (hf : Issues ok N (oddBits 2 (bound n M p)) (Q*C) G F)
    (x : W) (hx : ok x) (d : Bank × Bank × Bank)
    (hd : StoredSource.ready n p (oddBits 2 (bound n M p)) (Q*C) d)
    (r : ℕ) (scratch : Bank) (hs : r+(2+p)*n*oddWide 2 (bound n M p) ≤ scratch.size)
    (old : OddBank 2 (bound n M p)) (a : Bank)
    (ha : j+(2+p)*n*(bits (bound n M p)+1) ≤ a.size) :
    let B := bound n M p
    let z := StoredTraffic.odd B r scratch (feed (oddBits 2 B) M (Q*C) F l u) (x,d) old j a
    reply N M w j a z ∧ z.2 + paid n p B ≤
      StoredPhysical.charge n M p Q C j l r (save n p (Q*C)+G) := by
  let b := oddBits 2 (bound n M p)
  exact StoredPhysical.deliver (ok := ready ok n p b (Q*C)) o hn w hm hw
    C l (save n p (Q*C)+G) hQ (feed b M (Q*C) F l u) (x,d) ⟨hx,hd⟩
    (feed_good w hw hi hf) r scratch hs old a ha

end DyadicRank.StoredIssue
