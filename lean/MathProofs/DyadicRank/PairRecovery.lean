import MathProofs.DyadicRank.PairProfiles
import MathProofs.DyadicRank.JointRecovery
import MathProofs.DyadicRank.ShiftSolver

/-! One shared reverse sweep per prime. With no host divisions the
exclusion integer is one. The supplied rate prices each ring operation,
including one final multiplication per output coordinate. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Radix
variable {n p M : ℕ}

def primeWidth (B : ℕ) := Nat.clog 2 (PrimeTable.limitFor 1 (requests B))
def wideWidth (B : ℕ) := primeWidth B * requests B + 1
abbrev InitialBank (B : ℕ) := Arena.Word (primeWidth B * requests B)

theorem primes_fit (σ : PrimeTable.Screening) (B : ℕ) :
    ∀ q ∈ (σ.run 1 (requests B)).1, q ≤ 2^primeWidth B := by
  rw [(σ.spec 1 _).1]
  intro q hq
  exact (prime_bound 1 (requests B) q hq).trans (Nat.le_pow_clog (by decide) _)

theorem tape_entry_bound (o : Order (Fin n)) (N : Fin n → List (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (j : Role p × Fin n) :
    |entry N w j.1 j.2| ≤ (WordSieve.bound n M p : ℤ) := by
  have h := small_pin hw j.1 j.2
  have hb := WordSieve.radius o N hn M _ _ _ hm (h (.inl false)) (h (.inl true))
    (fun i : Fin p => h (.inr i))
  rw [Fintype.card_fin] at hb
  rw [← pin_eq o N hn w hm hw j.1 j.2]
  exact hb

def tapeFeed (ρ : ℕ) (a : Tape.Formula (Role p × Fin n)) (w : Rows n p) :
    Joint.Feed (Role p × Fin n) Unit :=
  fun q _ =>
    let y := a.all (weights (ZMod q.val) w)
    ⟨fun j => ((y.1 j).val,ρ),y.2*ρ,()⟩

def sweepLimit (ρ : ℕ) (N : Fin n → List (Fin n)) (p : ℕ) :=
  5*(1+volume N p*coefficient p)*ρ

theorem tapeFeed_good (ρ : ℕ) (N : Fin n → List (Fin n)) (w : Rows n p)
    (q : PrimeTape.Entry) :
    Joint.Good (fun _ => True) (tapeFeed ρ (circuit N p) w)
      (fun j => entry N w j.1 j.2) (sweepLimit ρ N p) ρ q := by
  intro _ _
  have ha := Tape.Formula.all_cost (circuit N p) (weights (ZMod q.val) w)
  have hb := Nat.mul_le_mul_left 5 (circuit_size N p)
  refine ⟨trivial,Nat.mul_le_mul_right ρ (ha.trans hb),?_⟩
  rintro ⟨s,a⟩
  exact ⟨congrArg ZMod.val (all_entries (R := ZMod q.val) N w s a),le_rfl⟩

def tapeProfile (σ : PrimeTable.Screening) (ρ : ℕ) (N : Fin n → List (Fin n))
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  let B := WordSieve.bound n M p
  let ps := σ.run 1 (requests B)
  let f := tapeFeed ρ (circuit N p) w
  let y := Joint.run (wideWidth B) B f () (certified σ 1 B Nat.one_pos)
    (primes_fit σ B) (PrimeTape.Shift.supplied σ 1 B Nat.one_pos) old
  (y.1,ps.2+y.2)

def tapeLimit (σ : PrimeTable.Screening) (ρ : ℕ) (N : Fin n → List (Fin n)) (M p : ℕ) :=
  let B := WordSieve.bound n M p
  (σ.run 1 (requests B)).2 + Joint.limit (primeWidth B) (wideWidth B) (requests B)
    (sweepLimit ρ N p) ρ ((2+p)*n)

set_option maxHeartbeats 800000 in
theorem tapeProfile_spec (σ : PrimeTable.Screening) (ρ : ℕ) (o : Order (Fin n))
    (N : Fin n → List (Fin n)) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    let y := tapeProfile σ ρ N M w old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ tapeLimit σ ρ N M p := by
  let B := WordSieve.bound n M p
  let qs := (σ.run 1 (requests B)).1
  have he : qs = moduli 1 B := (σ.spec 1 (requests B)).1
  have ht := PrimeTape.Shift.supplied σ 1 B Nat.one_pos
  have hk := PrimeTape.product_bits qs (primes_fit σ B)
  have hl : qs.length = requests B := ht
  rw [hl] at hk
  have hc : qs.Pairwise Nat.Coprime := by rw [he]; exact (moduli_spec 1 B Nat.one_pos).2.1
  have hs : 2*B < qs.prod := by rw [he]; exact (moduli_spec 1 B Nat.one_pos).2.2.2
  have h := Joint.run_spec (ok := fun _ : Unit => True) (w := ())
    (f := tapeFeed ρ (circuit N p) w) (H := sweepLimit ρ N p) (C := ρ)
    (b := primeWidth B) (k := wideWidth B) (B := B) (z := fun j => entry N w j.1 j.2)
    trivial (tape_entry_bound o N hn w hm hw) hc hs hk (certified σ 1 B Nat.one_pos)
    (primes_fit σ B) ht (fun q _ hq => tapeFeed_good ρ N w ⟨q,hq⟩) old
  have hcard : Fintype.card (Role p × Fin n) = (2+p)*n := by
    simp only [Role,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
  rw [hcard] at h
  exact ⟨h.1,Nat.add_le_add_left h.2 _⟩

theorem tapeProfile_sum (σ : PrimeTable.Screening) (ρ : ℕ) (o : Order (Fin n))
    (N : Fin n → List (Fin n)) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    (s : Role p) :
    ∑ a, (tapeProfile σ ρ N M w old).1 (s,a) = total N w := by
  rw [(tapeProfile_spec σ ρ o N hn M w hm hw old).1]
  exact sum_entry o N hn w hm hw s

end DyadicRank.Sieve.Pinned
