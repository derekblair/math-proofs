import MathProofs.DyadicRank.StoredHeadRounds
import MathProofs.DyadicRank.StoredHeadFamily
import MathProofs.DyadicRank.StoredWordSetup

/-! Replace the local-index schedule with addressed staging and
polls. Keep one route, the word arithmetic, inspection paths and
the previous linker. No local increment surcharge is needed. -/
noncomputable section
namespace DyadicRank.StoredHead
open Batch (bits)
open StoredStream (clean routing routing_le filters filters_eq readRate width)
open Route (Input route)
open StoredFast (oddBits)
open MomentLocal (quota)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p r : ℕ} {N : Input n} {d : Bank}

def extra (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n)) (N : Input n) (p : ℕ) (d : Bank) :=
  (route (clean N) (depth o) o.vertices).2 + (rounds σ B o N d).sum + (filters σ B o N p).sum

def bill (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n)) (N : Input n)
    (p w : ℕ) (d : Bank) :=
  let x := if hn : 0 < n then
    extra σ B (StoredPad.order o) (StoredPad.hostList N ⟨0,hn⟩) p d else 0
  x + StoredWord.bill σ B o N p 0 0 w

def unitCost (n e : ℕ) := readRate (n+n) + rate (bits (room n e)) (n+n)

def reserve (n e h p Q B w : ℕ) :=
  routing (n+n) (e+2*n) + StoredNet.reserve n e h p Q B
    (unitCost n e + StoredWord.rate (oddBits 2 B)) (width (n+n)+1) w

theorem bill_bound (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n))
    (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hd : room n (Arena.entries N) ≤ d.size) (w : ℕ) :
    bill σ B o N p w d ≤ reserve n (Arena.entries N) (depth o) p
      (quota n (Arena.entries N) r p) B w := by
  have hu := StoredWord.bill_bound σ B o hn hr hp ha (unitCost n (Arena.entries N))
    (width (n+n)+1) w
  refine le_trans ?_ (Nat.add_le_add_left hu (routing (n+n) (Arena.entries N+2*n)))
  dsimp only [bill,StoredWord.bill]
  by_cases h : 0 < n
  · let a : Fin n := ⟨0,h⟩
    let D := StoredPad.order o
    let G := StoredPad.hostList N a
    have ht := routing_le D G
    rw [show Arena.entries G = Arena.entries N+2*n from StoredPad.entries_eq N a] at ht
    have hv := rounds_le ((enlarged (N := N) a).trans_le hd) σ B D
    rw [access,enlarged] at hv
    have he : extra σ B D G p d ≤ routing (n+n) (Arena.entries N+2*n) +
        (StoredPivot.rounds σ B D G).sum * unitCost n (Arena.entries N) +
        (filters σ B D G p).sum := Nat.add_le_add_right (Nat.add_le_add ht hv) _
    simp only [dite_eq_left h]
    refine (Nat.add_le_add_right he _).trans_eq ?_
    rw [filters_eq]
    unfold StoredWord.front StoredNet.front
    dsimp only [D,G,a]
    ring
  · simp only [dite_eq_right h,zero_add]
    exact Nat.le_add_left _ _

end DyadicRank.StoredHead
