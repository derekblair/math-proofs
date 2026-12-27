import MathProofs.DyadicRank.PoolProgram
import MathProofs.DyadicRank.PoolRecovery

/-! Scoped signed queries. An inner call uses the free suffix.
Both branches pop the outer allocation on the memory returned by
the inner call. Only a successful branch resumes the prime pass. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Pool
open Route (Input)
open Reservation (request)
variable {n p : ℕ} {α : Type}

abbrev Answer (n p : ℕ) := (Role p × Fin n → ℤ) × ℕ

def Correct (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (y : Answer n p) : Prop :=
  y.1 = (fun j => entry N w j.1 j.2) ∧
    y.2 + reservationSaving N p ≤ reservationLimit σ N M p + overhead n

def call (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) : Program n (Answer n p) :=
  fun a => solve a σ N M w old

theorem call_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    Spec (call σ N M w old) (demand N p) (Correct σ N M w) := by
  intro a ha
  unfold call
  by_cases hr : Room a (request N p)
  · obtain ⟨y,b,hy,hb,hc⟩ := solve_spec ha σ o N hn M w hm hw old hr
    rw [hy]
    exact ⟨hb,(fits_demand a N p).mpr hr,hc⟩
  · rw [(solve_reject ha σ N M w old).mpr hr]
    exact ⟨⟨rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩,mt (fits_demand a N p).mp hr⟩

def nested (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) (f : Program n α) :
    Program n (Answer n p × α) := fun a =>
  match load a N p with
  | none => (none,a)
  | some (l,c,d) =>
    let z := f l.bank
    let resumed := {l with bank := z.2}
    (z.1.map (fun x => (evaluate σ M w old resumed c d,x)),release resumed)

variable {f : Program n α} {d : Need} {P : α → Prop}

private theorem resumed_correct {a b : Store n} (ha : Valid a)
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) (hr : Room a (request N p))
    (hb : Restored (issued a N p).bank b) :
    let fee := Growth.surcharge N p + Scratch.surcharge N p + Reservation.surcharge N p
    Correct σ N M w (evaluate σ M w old {issued a N p with bank := b} (Forward.price N p) fee) := by
  simp only [evaluate,finish_restored σ M w old ha hr hb]
  exact reservation_bound σ o N hn M w hm hw old (evaluate_eq ha σ N M w old hr)

theorem Spec.nested (hf : Spec f d P) (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    Spec (Pool.nested σ N M w old f) (simultaneous (demand N p) d)
      (fun z => Correct σ N M w z.1 ∧ P z.2) := by
  intro a ha
  by_cases hr : Room a (request N p)
  · simp only [Pool.nested,load_eq ha hr]
    have h := hf _ (issued_valid ha hr)
    rcases hx : f (issued a N p).bank with ⟨x | x,b⟩
    · rw [hx] at h
      exact ⟨pop_outer ha hr h.1,fun ht => h.2 ((fits_inner ha hr d).mpr ht)⟩
    · rw [hx] at h
      have hp : Fits (issued a N p).bank d ∧ P x := h.2
      exact ⟨pop_outer ha hr h.1,(fits_inner ha hr d).mp hp.1,
        resumed_correct ha σ o N hn M w hm hw old hr h.1,hp.2⟩
  · have hz := (load_none_iff ha N p).mpr hr
    simp only [Pool.nested,hz]
    exact ⟨⟨rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩,mt (fits_outer a N p d) hr⟩

end DyadicRank.Sieve.Pinned.Discovery.Pool
