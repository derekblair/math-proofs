import MathProofs.DyadicRank.PoolFinish
import MathProofs.DyadicRank.ReservationRecovery

/-! A signed call returns the pool for reuse. A rejected call
returns the entire original store, including the free suffix. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Pool
open Route (Input)
open Reservation (request pay credit)
variable {n p : ℕ} {a : Store n}

def evaluate (σ : PrimeTable.Screening) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) (l : Lease n) (cost extra : ℕ) :=
  pay (extra + l.charge) (finish σ M w old l cost)

def solve (a : Store n) (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  match load a N p with
  | none => (none,a)
  | some z => (some (evaluate σ M w old z.1 z.2.1 z.2.2),release z.1)

theorem solve_reject (ha : Valid a) (σ : PrimeTable.Screening) (N : Input n) (M : ℕ)
    (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :
    solve a σ N M w old = (none,a) ↔ ¬ Room a (request N p) := by
  rw [← load_none_iff ha]
  unfold solve
  cases load a N p <;> simp

theorem evaluate_eq (ha : Valid a) (σ : PrimeTable.Screening) (N : Input n) (M : ℕ)
    (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) (hr : Room a (request N p)) :
    let d := Growth.surcharge N p + Scratch.surcharge N p + Reservation.surcharge N p
    pay (credit N p) (evaluate σ M w old (issued a N p) (Forward.price N p) d) =
      pay (Reservation.surcharge N p + overhead n) (scratchProfile σ N M w old) := by
  have hf := finish_eq σ M w old ha hr
  dsimp only
  rw [evaluate,charge_eq,scratchProfile_eq,growthProfile_eq,← hf]
  simp only [pay]
  exact Prod.ext rfl (by dsimp only; ac_rfl)

theorem solve_eq (ha : Valid a) (σ : PrimeTable.Screening) (N : Input n) (M : ℕ)
    (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) (hr : Room a (request N p)) :
    ∃ y b, solve a σ N M w old = (some y,b) ∧ Restored a b ∧
      pay (credit N p) y = pay (Reservation.surcharge N p + overhead n)
        (scratchProfile σ N M w old) := by
  rw [solve,load_eq ha hr]
  exact ⟨_,_,rfl,release_spec ha hr,evaluate_eq ha σ N M w old hr⟩

theorem solve_spec (ha : Valid a) (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    (hr : Room a (request N p)) :
    ∃ y b, solve a σ N M w old = (some y,b) ∧ Restored a b ∧
      y.1 = (fun j => entry N w j.1 j.2) ∧
      y.2 + reservationSaving N p ≤ reservationLimit σ N M p + overhead n := by
  obtain ⟨y,b,hy,hb,hc⟩ := solve_eq ha σ N M w old hr
  exact ⟨y,b,hy,hb,reservation_bound σ o N hn M w hm hw old hc⟩

theorem solve_sum (ha : Valid a) (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    (hr : Room a (request N p)) :
    ∃ y b, solve a σ N M w old = (some y,b) ∧ Restored a b ∧
      ∀ s : Role p, ∑ x, y.1 (s,x) = total N w := by
  obtain ⟨y,b,hy,hb,he,_⟩ := solve_spec ha σ o N hn M w hm hw old hr
  exact ⟨y,b,hy,hb,fun s => by rw [he]; exact sum_entry o N hn w hm hw s⟩

end DyadicRank.Sieve.Pinned.Discovery.Pool
