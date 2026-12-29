import MathProofs.DyadicRank.StoredWordPass
import MathProofs.DyadicRank.StoredWordAccess
import MathProofs.DyadicRank.StoredWordPanelSupply
import MathProofs.DyadicRank.StoredWordSchedule

/-! The route is prepared once. For each prime include the actual
comparison and cursor columns, the measured field arithmetic, the trie nodes
for openings and probes and the earlier emission and inspection prices. -/
noncomputable section
namespace DyadicRank.StoredStream
open Route (Input route)
open StoredFast (oddBits)
open MomentLocal (quota)
variable {n p r : ℕ} {N : Input n}

def extra (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n)) (N : Input n) :=
  (route (clean N) (depth o) o.vertices).2 + (rounds σ B o N).sum

def bill (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n)) (N : Input n)
    (p v w : ℕ) :=
  let x := if hn : 0 < n then
    extra σ B (StoredPad.order o) (StoredPad.hostList N ⟨0,hn⟩) else 0
  x + StoredWord.bill σ B o N p 0 v w

def pivotRate (m b : ℕ) := readRate m + width m + StoredWord.rate b

def reserve (n e d p Q B v w : ℕ) :=
  routing (n+n) (e+2*n) +
    StoredNet.reserve n e d p Q B (pivotRate (n+n) (oddBits 2 B)) v w

theorem bill_bound (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n))
    (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) (v w : ℕ) :
    bill σ B o N p v w ≤ reserve n (Arena.entries N) (depth o) p
      (quota n (Arena.entries N) r p) B v w := by
  have hu := StoredWord.bill_bound σ B o hn hr hp ha (readRate (n+n)+width (n+n)) v w
  refine le_trans ?_ (Nat.add_le_add_left hu (routing (n+n) (Arena.entries N+2*n)))
  dsimp only [bill,StoredWord.bill]
  by_cases h : 0 < n
  · let a : Fin n := ⟨0,h⟩
    let D := StoredPad.order o
    let A := StoredPad.hostList N a
    have ht := routing_le D A
    rw [show Arena.entries A = Arena.entries N+2*n from StoredPad.entries_eq N a] at ht
    have he : extra σ B D A ≤ routing (n+n) (Arena.entries N+2*n) +
        (StoredPivot.rounds σ B D A).sum * (readRate (n+n)+width (n+n)) :=
      Nat.add_le_add ht (rounds_le σ B D A)
    simp only [dite_eq_left h]
    refine (Nat.add_le_add_right he _).trans_eq ?_
    unfold StoredWord.front StoredNet.front
    dsimp only [D,A,a]
    ring
  · simp only [dite_eq_right h,zero_add]
    exact Nat.le_add_left _ _

end DyadicRank.StoredStream
