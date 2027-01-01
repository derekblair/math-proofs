import MathProofs.DyadicRank.StoredDispatchGenerator
import MathProofs.DyadicRank.StoredIssueSigned

/-! Setup, compilation, record counting and execution share a single
bill. The only once-per-host costs here are reading the input and
preparing the two list orientations and the routed directory. -/
noncomputable section
namespace DyadicRank.StoredDispatch
open Batch (bits)
open MomentLocal (quota)
open StoredFast (oddBits oddWide OddBank)
open StoredNet (coefficient)
open StoredPhysical (save paid)
open StoredTraffic (Image)
open StoredCover (reply)
open WordSieve (bound)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p r M j l : ℕ} {N : Route.Input n} {g d u : Bank}

def execute (o : Order (Fin n)) (e p r M w L : ℕ) (g d : Bank) (x : Work)
    (l : ℕ) (u : Bank) (v : Bank × Bank × Bank) (i : ℕ) (scratch : Bank)
    (prev : OddBank 2 (bound n M p)) (j : ℕ) (a : Bank) :=
  let B := bound n M p
  let b := oddBits 2 B
  let t := generate o e p b r w g d
  let z := StoredTraffic.odd B i scratch (StoredIssue.counted b M L t.1 l u) (x,v) prev j a
  (z.1,z.2+t.2)

def charge (n e h p r M w j l i : ℕ) :=
  let b := oddBits 2 (bound n M p)
  let Q := quota n e r p
  let C := coefficient n p b
  let L := Q*C
  let G := budget n e h p b r Q w
  StoredPhysical.charge n M p Q C j l i (save n p L+G+L*bits (L+1)) + initial n e

theorem add_price {rows : Rows n p} {a : Bank} {c t F T : ℕ} {z : Bank × ℕ}
    (h : reply N M rows j a z ∧ z.2+c ≤ F) (ht : t ≤ T) :
    reply N M rows j a (z.1,z.2+t) ∧ z.2+t+c ≤ F+T := by
  rw [Nat.add_right_comm]
  exact ⟨h.1,Nat.add_le_add h.2 ht⟩

set_option maxHeartbeats 1200000 in
theorem deliver (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (rows : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (rows i))
    (hi : Image l M rows u) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : MomentStream.Encoded N g) (hd : space n (Arena.entries N) ≤ d.size) (w : ℕ) :
    let e := Arena.entries N
    let B := bound n M p
    let b := oddBits 2 B
    let L := quota n e r p * coefficient n p b
    ∀ (x : Work), Ready (n+n) b r x →
    ∀ (v : Bank × Bank × Bank), StoredSource.ready n p b L v →
    ∀ (i : ℕ) (scratch : Bank), i+(2+p)*n*oddWide 2 B ≤ scratch.size →
    ∀ (prev : OddBank 2 B) (a : Bank), j+(2+p)*n*(bits B+1) ≤ a.size →
      let z := execute o e p r M w L g d x l u v i scratch prev j a
      reply N M rows j a z ∧ z.2 + paid n p B ≤ charge n e (depth o) p r M w j l i := by
  intro e B b L x hx v hv i scratch hs prev a hout
  have hQ : n ≤ quota n e r p := (Nat.le_succ n).trans (MomentLocal.quota_base _ _ hr hp).1
  have h := StoredIssue.signed o hn rows hm hw hi (coefficient n p b) hQ
    (issues o hn hr hp ha hg hd b w) x hx v hv i scratch hs prev a hout
  exact add_price h (initial_le o p b r w hg d)

end DyadicRank.StoredDispatch
