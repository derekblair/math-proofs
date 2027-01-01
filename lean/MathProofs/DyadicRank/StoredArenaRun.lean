import MathProofs.DyadicRank.StoredArenaExecute
import MathProofs.DyadicRank.StoredArenaZeroReady

/-! The same reader works with freshly initialized banks or a copy
of a supplied dirty region. Capacity and price are fixed before the
prime loop, independently of the modular ranks it discovers. -/
noncomputable section
namespace DyadicRank.StoredArena
open Batch (bits)
open MomentLocal (quota)
open StoredFast (oddBits OddBank)
open StoredNet (coefficient)
open StoredPhysical (paid)
open StoredCover (reply)
open WordSieve (bound)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p r M j l : ℕ} {N : Route.Input n} {d u : Bank}

def room (n e p r M : ℕ) :=
  let B := bound n M p
  let b := oddBits 2 B
  capacity n e p b r (quota n e r p * coefficient n p b) B

def supply (n e p r M : ℕ) (src : Option Bank) (_ : Unit) :=
  let B := bound n M p
  let b := oddBits 2 B
  let L := quota n e r p * coefficient n p b
  match src with
  | none => fresh n e p b r L B
  | some a => prepare n e p b r L B a

def provision (n e p r M : ℕ) (src : Option Bank) :=
  let B := bound n M p
  let b := oddBits 2 B
  let L := quota n e r p * coefficient n p b
  match src with
  | none => freshPrice n e p b r L B
  | some _ => price n e p b r L B

def run (n e p r M : ℕ) (d : Bank) (hd : StoredThread.space n e ≤ d.size)
    (l : ℕ) (u : Bank) (src : Option Bank) (prev : OddBank 2 (bound n M p))
    (j : ℕ) (a : Bank) :=
  execute n e p r M d hd l u (supply n e p r M src) prev j a

def bill (n e p r M j l : ℕ) (src : Option Bank) :=
  charge n e p r M j l (provision n e p r M src)

set_option maxHeartbeats 2200000 in
theorem run_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (rows : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (rows i))
    (hi : StoredTraffic.Image l M rows u)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : StoredInput.Image o N d) (hd : StoredThread.space n (Arena.entries N) ≤ d.size)
    (src : Option Bank) (hsrc : ∀ c ∈ src, room n (Arena.entries N) p r M ≤ c.size)
    (prev : OddBank 2 (bound n M p)) (a : Bank) (hout : j+(2+p)*n*(bits (bound n M p)+1) ≤ a.size) :
    let e := Arena.entries N
    let z := run n e p r M d hd l u src prev j a
    z.1 = true ∧ reply N M rows j a z.2 ∧
      z.2.2 + paid n p (bound n M p) ≤ bill n e p r M j l src := by
  intro e
  refine execute_spec (T := provision n e p r M src) o hn rows hm hw hi hr hp ha hg hd
    (supply n e p r M src) ?_ prev a hout
  let B := bound n M p
  let b := oddBits 2 B
  let L := quota n e r p * coefficient n p b
  cases src with
  | none => exact fresh_spec n e p b r L B
  | some c =>
    exact prepare_spec (n := n) (e := e) (p := p) (b := b) (r := r)
      (L := L) (B := B) (hsrc c rfl)

theorem saving (n e p r M j l : ℕ) (c : Bank) :
    let H := room n e p r M
    bill n e p r M j l none + H*(bits H+2) = bill n e p r M j l (some c) := by
  simp only [room,bill,charge,provision,Nat.add_assoc,fresh_saving]

end DyadicRank.StoredArena
