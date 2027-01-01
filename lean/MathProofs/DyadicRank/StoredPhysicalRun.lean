import MathProofs.DyadicRank.StoredPhysicalShared

/-! All three fast branches share one numbered source across primes.
A miss pays for the original walk survey and repeats source preparation
at each prime, even if the fallback later accepts a common tape. -/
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
open StoredChain (select admitted setup price commonRate)

def run (N : Route.Input n) (p M Q C l : ℕ) (u : Bank) (d : Bank × Bank × Bank)
    (r : ℕ) (scratch : Bank) (old : OddBank 2 (bound n M p)) (j : ℕ) (a : Bank) :=
  let L := Q*C
  match select N p Q with
  | some P =>
    let y := shared M L P l u d r scratch old j a
    (y.1,y.2+setup N p Q)
  | none =>
    let B := bound n M p
    let g := changing (oddBits 2 B) M L (StoredSynth.dispatch N p L) l u
    let y := StoredTraffic.odd B r scratch g d old j a
    (y.1,y.2+(StoredSynth.prepare N p + setup N p Q))

def hitPrice (n e M p Q C j l r : ℕ) :=
  charge n M p Q C j l r 0 + save n p (Q*C) + price n e p Q

set_option maxHeartbeats 2400000 in
theorem hit_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i)) (hi : Image l M w u)
    (hp : 0 < p) (hu : n+1 ≤ Q) (he : Arena.entries N ≤ Q)
    (ht : admitted N Q) (hc : commonRate p ≤ C)
    (d : Bank × Bank × Bank) (hd : StoredSource.ready n p (oddBits 2 (bound n M p)) (Q*C) d)
    (r : ℕ) (scratch : Bank) (hs : r+(2+p)*n*oddWide 2 (bound n M p) ≤ scratch.size)
    (old : OddBank 2 (bound n M p)) (a : Bank)
    (ha : j+(2+p)*n*(bits (bound n M p)+1) ≤ a.size) :
    let z := run N p M Q C l u d r scratch old j a
    reply N M w j a z ∧
      z.2 + paid n p (bound n M p) ≤ hitPrice n (Arena.entries N) M p Q C j l r := by
  obtain ⟨P,hP,hv,hc',hl,hk⟩ := StoredChain.ready hn hp hu he ht
  have hx := Nat.mul_le_mul_left Q hc
  have hvalid : ∀ q, Valid N (Q*C) q P :=
    fun q => ⟨hv q,hc',hl.trans hx,hk.trans hx⟩
  have out := shared_spec (N := N) (M := M) (Q := Q) (j := j) (l := l) (u := u)
    o hn w hm hw hi C ((Nat.le_succ n).trans hu) P hvalid d hd r scratch hs old a ha
  have result := append_reply out.1 out.2 (StoredChain.setup_bound N p hu he)
  simp only [run,hP]
  exact result

end DyadicRank.StoredPhysical
