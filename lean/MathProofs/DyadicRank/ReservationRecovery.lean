import MathProofs.DyadicRank.ReservationFinish
import MathProofs.DyadicRank.ReservationFresh

/-! The guarded run can return a capacity failure before any
destination write. On success it preserves every signed entry.
Price a bank provider separately from the two sweeps. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Route (Input)
open Discovery.Reservation (Lengths Banks Enough request pay credit)
variable {n p : ℕ}

namespace Discovery.Reservation

def solve (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) (provide : Lengths n → Banks n)
    (cost : ℕ → ℕ → ℕ) :=
  (load provide N p).map fun z =>
    let u := finish σ M w old z.1 z.2.1
    pay (z.2.2 + cost z.1.heads.pos.val z.1.data.pos.val) u

theorem solve_none_iff (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) (provide : Lengths n → Banks n)
    (cost : ℕ → ℕ → ℕ) :
    solve σ N M w old provide cost = none ↔ ¬ Enough (provide (request N p)) N p := by
  rw [← load_none_iff]
  unfold solve
  cases load provide N p <;> simp

theorem solve_eq (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) (provide : Lengths n → Banks n)
    (cost : ℕ → ℕ → ℕ) (ha : Enough (provide (request N p)) N p) :
    ∃ y, solve σ N M w old provide cost = some y ∧
      pay (credit N p) y = pay (surcharge N p + cost (eligible N p).card (Packed.imageCount N p))
        (scratchProfile σ N M w old) := by
  obtain ⟨he,hu⟩ := (output_spec ha).lengths
  simp only [solve,load_eq provide ha,Option.map_some,he,hu]
  refine ⟨_,rfl,?_⟩
  have hf := finish_eq σ M w old ha
  rw [scratchProfile_eq,growthProfile_eq,← hf]
  simp only [pay]
  exact Prod.ext rfl (by dsimp only; ac_rfl)

end Discovery.Reservation

def reservationSaving (N : Input n) (p : ℕ) := credit N p + forwardSaving N p

def reservationLimit (σ : PrimeTable.Screening) (N : Input n) (M p : ℕ) :=
  scratchLimit σ N M p + Discovery.Reservation.limit N p

theorem reservation_bound (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    {y : (Role p × Fin n → ℤ) × ℕ} {c : ℕ}
    (hb : pay (credit N p) y = pay (Discovery.Reservation.surcharge N p + c)
      (scratchProfile σ N M w old)) :
    y.1 = (fun j => entry N w j.1 j.2) ∧
      y.2 + reservationSaving N p ≤ reservationLimit σ N M p + c := by
  obtain ⟨he,hc⟩ := scratchProfile_spec σ o N hn M w hm hw old
  refine ⟨(congrArg Prod.fst hb).trans he,?_⟩
  have ht := congrArg Prod.snd hb
  simp only [pay] at ht
  rw [reservationSaving,← Nat.add_assoc,ht,Nat.add_right_comm,reservationLimit,Nat.add_assoc
    (scratchLimit σ N M p)]
  exact Nat.add_le_add hc (Nat.add_le_add_right (Discovery.Reservation.surcharge_le N p) _)

theorem reservation_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    (provide : Lengths n → Banks n) (cost : ℕ → ℕ → ℕ) (ha : Enough (provide (request N p)) N p) :
    ∃ y, Discovery.Reservation.solve σ N M w old provide cost = some y ∧
      y.1 = (fun j => entry N w j.1 j.2) ∧
      y.2 + reservationSaving N p ≤ reservationLimit σ N M p +
        cost (eligible N p).card (Discovery.Packed.imageCount N p) := by
  obtain ⟨y,hy,hb⟩ := Discovery.Reservation.solve_eq σ N M w old provide cost ha
  exact ⟨y,hy,reservation_bound σ o N hn M w hm hw old hb⟩

end DyadicRank.Sieve.Pinned
