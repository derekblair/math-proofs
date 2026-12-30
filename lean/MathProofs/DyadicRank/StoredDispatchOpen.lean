import MathProofs.DyadicRank.StoredDispatchRank
import MathProofs.DyadicRank.StoredBankStrip
import MathProofs.DyadicRank.StoredWordNodes

/-! Attach the opening price to the actual candidate set. Once its final
size is known, the replay and selected-row probes need just three counts. -/
noncomputable section
namespace DyadicRank.StoredDispatch
open Batch (bits)
open StoredHead (capacity)
open StoredBank (Feed Supplies heads)
open StoredStream (sorted width readRate)
open StoredPivot (mat plan cutFee)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} [LinearOrder I] {n q : ℕ} [Fact q.Prime]
  {N : Route.Input n} {d : Bank}

def opens (H : ℕ) (d : Bank) (L : I → List (Fin n)) : Feed I n :=
  fun t =>
    let z := heads H d L t
    (z.1,z.2+t.card*(width n+1))

theorem opens_spec (q : ℕ) [Fact q.Prime] (hd : capacity N ≤ d.size)
    (l u : Finset (Fin n)) :
    Supplies q (StoredHead.rate (bits (capacity N)) n + (width n+1))
      (Sparse.support N l u)
      (opens (bits (capacity N)) d (sorted (Sparse.support N l u))) := by
  intro t
  obtain ⟨he,hc⟩ := StoredBank.heads_spec q hd l u t
  refine ⟨he,?_⟩
  rw [Nat.mul_add]
  exact Nat.add_le_add hc (Nat.mul_le_mul_right _
    (StoredStream.opens_le (q := q) (Sparse.support N l u) t))

def probes (v w k : ℕ) := v*(k*(k+1))+w*k

theorem probes_eq (N : Route.Input n) (s t : Finset (Fin n)) :
    let R := Sparse.support N s t
    let k := (plan (ZMod q) R).ids.card
    probes s.card t.card k = StoredStream.probes q R (plan (ZMod q) R).ids + t.card*k := by
  dsimp only [probes,StoredStream.probes]
  rw [(basis_length (ZMod q) _).1,Fintype.card_coe]

theorem probes_le (N : Route.Input n) (s t : Finset (Fin n)) :
    let k := (plan (ZMod q) (Sparse.support N s t)).ids.card
    probes s.card t.card k ≤ cutFee q N s t := by
  dsimp only
  rw [probes_eq (q := q) N s t]
  refine le_trans ?_ (StoredStream.requests_le (q := q) N s t)
  unfold StoredStream.requestsAt
  exact Nat.add_le_add_right (Nat.le_add_left _ _) _

end DyadicRank.StoredDispatch
