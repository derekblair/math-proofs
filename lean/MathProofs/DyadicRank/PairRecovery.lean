import MathProofs.DyadicRank.PairWords
import MathProofs.DyadicRank.ShiftSolver

/-! One shared reverse sweep per prime. With no host divisions the
exclusion integer is one. The shared charge prices word operations
for the whole sweep, independent of which coordinate is read. -/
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

/-- Shared signed reconstruction for any division-free profile feed.
The workspace invariant follows the feed through the prime bank. -/
def recoverFeed {W : Type} (σ : PrimeTable.Screening) (M : ℕ)
    (f : Joint.Feed (Role p × Fin n) W) (u : W) (old : InitialBank (WordSieve.bound n M p)) :=
  let B := WordSieve.bound n M p
  let ps := σ.run 1 (requests B)
  let y := Joint.run (wideWidth B) B f u (certified σ 1 B Nat.one_pos)
    (primes_fit σ B) (PrimeTape.Shift.supplied σ 1 B Nat.one_pos) old
  (y.1,ps.2+y.2)

def feedLimit (σ : PrimeTable.Screening) (n M p H C : ℕ) :=
  let B := WordSieve.bound n M p
  (σ.run 1 (requests B)).2 + Joint.limit (primeWidth B) (wideWidth B) (requests B) H C ((2+p)*n)

set_option maxHeartbeats 800000 in
theorem recoverFeed_spec {W : Type} (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Fin n → List (Fin n)) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    {ok : W → Prop} {u : W} (hu : ok u) {f : Joint.Feed (Role p × Fin n) W} {H C : ℕ}
    (hf : ∀ q : PrimeTape.Entry, q.val ≤ 2^primeWidth (WordSieve.bound n M p) →
      Joint.Good ok f (fun j => entry N w j.1 j.2) H C q) :
    let y := recoverFeed σ M f u old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ feedLimit σ n M p H C := by
  let B := WordSieve.bound n M p
  let qs := (σ.run 1 (requests B)).1
  have he : qs = moduli 1 B := (σ.spec 1 (requests B)).1
  have ht := PrimeTape.Shift.supplied σ 1 B Nat.one_pos
  have hk := PrimeTape.product_bits qs (primes_fit σ B)
  have hl : qs.length = requests B := ht
  rw [hl] at hk
  have hc : qs.Pairwise Nat.Coprime := by rw [he]; exact (moduli_spec 1 B Nat.one_pos).2.1
  have hs : 2*B < qs.prod := by rw [he]; exact (moduli_spec 1 B Nat.one_pos).2.2.2
  have h := Joint.run_spec (ok := ok) (w := u) (f := f) (H := H) (C := C)
    (b := primeWidth B) (k := wideWidth B) (B := B) (z := fun j => entry N w j.1 j.2)
    hu (tape_entry_bound o N hn w hm hw) hc hs hk (certified σ 1 B Nat.one_pos)
    (primes_fit σ B) ht (fun q h hq => hf ⟨q,hq⟩ (primes_fit σ B q h)) old
  have hcard : Fintype.card (Role p × Fin n) = (2+p)*n := by
    simp only [Role,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
  rw [hcard] at h
  exact ⟨h.1,Nat.add_le_add_left h.2 _⟩

def tapeProfile (σ : PrimeTable.Screening) (N : Fin n → List (Fin n))
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  recoverFeed σ M (tapeFeed (primeWidth (WordSieve.bound n M p)) M (circuit N p) w) () old

def tapeLimit (σ : PrimeTable.Screening) (N : Fin n → List (Fin n)) (M p : ℕ) :=
  let b := primeWidth (WordSieve.bound n M p)
  feedLimit σ n M p (sweepLimit b N p) (pointLimit b M)

set_option maxHeartbeats 800000 in
theorem tapeProfile_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Fin n → List (Fin n)) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    let y := tapeProfile σ N M w old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ tapeLimit σ N M p := by
  exact recoverFeed_spec σ o N hn M w hm hw old (ok := fun _ : Unit => True)
    (u := ()) trivial (tapeFeed_good (b := primeWidth (WordSieve.bound n M p)) N w hw)

theorem tapeProfile_sum (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Fin n → List (Fin n)) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    (s : Role p) :
    ∑ a, (tapeProfile σ N M w old).1 (s,a) = total N w := by
  rw [(tapeProfile_spec σ o N hn M w hm hw old).1]
  exact sum_entry o N hn w hm hw s

end DyadicRank.Sieve.Pinned
