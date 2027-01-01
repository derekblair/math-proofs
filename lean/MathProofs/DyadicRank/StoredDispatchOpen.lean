import MathProofs.DyadicRank.StoredDispatchRank
import MathProofs.DyadicRank.StoredBankStrip
import MathProofs.DyadicRank.StoredWordNodes

/-! Attach the opening price to the actual candidate set. Once its final
size is known, the replay and selected-row probes need just three counts. -/
noncomputable section
namespace DyadicRank.StoredDispatch
open StoredBank (Feed Supplies)
open StoredStream (sorted width readRate)
open StoredPivot (plan cutFee)
variable {I : Type} [LinearOrder I] {n q U : ℕ} [Fact q.Prime]

abbrev Source (n : ℕ) :=
  (s : Finset (Fin n)) → (s → List (Fin n)) → Feed s n

def Covers (N : Route.Input n) (q U : ℕ) [Fact q.Prime] (f : Source n) :=
  ∀ s t : Finset (Fin n), Supplies q U (Sparse.support N s t)
    (f s (sorted (Sparse.support N s t)))

def opens (f : Feed I n) : Feed I n :=
  fun t =>
    let z := f t
    (z.1,z.2+t.card*(width n+1))

theorem opens_spec {R : I → Finset (Fin n)} {f : Feed I n} (hf : Supplies q U R f) :
    Supplies q (U + (width n+1)) R (opens f) := by
  intro t
  obtain ⟨he,hc⟩ := hf t
  refine ⟨he,?_⟩
  rw [Nat.mul_add]
  exact Nat.add_le_add hc (Nat.mul_le_mul_right _ (StoredStream.opens_le (q := q) R t))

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
