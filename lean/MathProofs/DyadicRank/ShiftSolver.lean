import MathProofs.DyadicRank.ShiftRate
import MathProofs.DyadicRank.RoutedSolver

/-! Feed exactly the requested number of screened primes into the
fixed bank. Its initial contents are arbitrary. No array or previous
charge enters the query or the reverse driver. -/
noncomputable section
namespace DyadicRank.Radix.PrimeTape.Shift
open Arena
variable {W : Type}

theorem supplied (σ : PrimeTable.Screening) (D B : ℕ) (hd : 0 < D) :
    (σ.run D (requests B)).1.length = requests B := by
  rw [(σ.spec D _).1]
  exact (moduli_spec D B hd).1

def generateBank (σ : PrimeTable.Screening) (D : ℕ) (hd : 0 < D) (b k B : ℕ)
    (ask : Query W) (w : W) (hb : ∀ q ∈ (σ.run D (requests B)).1, q ≤ 2^b)
    (old : Word (b*requests B)) :=
  let s := sweepBank b k B (requests B) ask w (σ.run D (requests B)).1
    (certified σ D B hd) hb (supplied σ D B hd) old
  ((Wide.finish k B s.value.val).1,s.work)

theorem generateBank_eq (σ : PrimeTable.Screening) (D : ℕ) (hd : 0 < D) (b k B : ℕ)
    (f : WorkingOracle W) (w : W) (hb : ∀ q ∈ (σ.run D (requests B)).1, q ≤ 2^b)
    (hf : fitsCuts b k B (requests B) f w (σ.run D (requests B)).1 (certified σ D B hd))
    (old : Word (b*requests B)) :
    let z := generateTape σ D hd b k B f w
    generateBank σ D hd b k B (unpriced f) w hb old = (z.1.1,z.2) := by
  obtain ⟨_,hx,hw⟩ := sweepBank_spec (supplied σ D B hd) hb hf old
  exact Prod.ext (congrArg (fun x => (Wide.finish k B x).1) hx) hw

end DyadicRank.Radix.PrimeTape.Shift

namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier
open Radix.PrimeTape (unpriced)
open Radix.PrimeTape.Shift (generateBank generateBank_eq)
variable {n r : ℕ}

abbrev BankWord (n M p : ℕ) :=
  Word (WordSieve.bits n M p * Radix.requests (WordSieve.bound n M p))

/-- Recover the sharp bound q ≤ 2^b from the actual exclusion product.
A bound by the width of a padded array cell alone would be insufficient. -/
theorem prepared_width (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M p : ℕ) (query : StoreQuery o) :
    let a := prepareRun A α o N M p query
    ∀ q ∈ (σ.run (max 1 a.divisor) (Radix.requests (WordSieve.bound n M p))).1,
      q ≤ 2^WordSieve.bits n M p := by
  let v := restore n (Arena.compile o N)
  let D := divisors (depth o) o.vertices (boards 0 o v)
  have e := (compiled o N).1
  have hd : 0 < D := (capture_bounds 0 e.tree).1
  have he : (prepareRun A α o N M p query).divisor = D := by
    simp only [prepareRun,prepareHost,(save_spec o N hr hp).1,(form_spec A e.tree).1,D,boards,v]
  dsimp only
  rw [he,max_eq_right hd,(σ.spec D _).1]
  intro q hq
  exact (Nat.le_pow_clog (by decide : 1 < 2) q).trans
    (Nat.pow_le_pow_right (by decide) (screened_width 0 e M p q hq))

def solveShift (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M p : ℕ) (query : StoreQuery o) (old : BankWord n M p) :=
  let a := prepareRun A α o N M p query
  let hd : 0 < max 1 a.divisor := Nat.lt_of_succ_le (le_max_left _ _)
  (generateBank σ (max 1 a.divisor) hd (WordSieve.bits n M p) (WordSieve.wide n M p)
    (WordSieve.bound n M p) (unpriced a.feed) a.seed
    (prepared_width σ A α o N hr hp M p query) old).1

def shiftCharge (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M p : ℕ) (query : StoreQuery o) :=
  let a := prepareRun A α o N M p query
  let hd : 0 < max 1 a.divisor := Nat.lt_of_succ_le (le_max_left _ _)
  let b := WordSieve.bits n M p
  let k := WordSieve.wide n M p
  let B := WordSieve.bound n M p
  a.cost+(Radix.generateWith σ (max 1 a.divisor) hd b k B a.feed a.seed).1.2 +
    Radix.PrimeTape.Shift.units b k (Radix.requests B)

theorem shiftCharge_lt (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M p : ℕ) (query : StoreQuery o) :
    shiftCharge σ A α o N M p query < routedCharge σ A α o N M p query := by
  obtain ⟨hb,hk,hl⟩ := Radix.PrimeTape.Shift.parameters n M p
  exact Nat.add_lt_add_left (Radix.PrimeTape.Shift.below_ports hb hk hl) _

theorem shift_transport (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M p : ℕ) (query : StoreQuery o) :
    let b := WordSieve.bits n M p
    let k := WordSieve.wide n M p
    let t := Radix.requests (WordSieve.bound n M p)
    shiftCharge σ A α o N M p query + Radix.PrimeTape.fee b t =
      (solve σ A α o N M p query).2 + Radix.PrimeTape.Shift.units b k t := by
  simp only [shiftCharge,solve,Radix.PrimeTape.Overlay.tape_charge]
  ring

def shiftBudget (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (r M p c : ℕ) :=
  let b := WordSieve.bits n M p
  let k := WordSieve.wide n M p
  let t := Radix.requests (WordSieve.bound n M p)
  budget σ A α o N r M p c - Radix.PrimeTape.fee b t + (max 1 t * Radix.fee b k)/5

set_option maxHeartbeats 1000000 in
theorem solveShift_spec (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M p : ℕ) (query : StoreQuery o) (z : ℤ) (c : ℕ) (hz : |z| ≤ (WordSieve.bound n M p : ℤ))
    (hu : ∀ q (h : Nat.Prime q), q ≤ 2^WordSieve.bits n M p →
      ∀ u : Store (Fin n) (ZMod q) (depth o), Fits r (depth o) u →
      Holds (edge (ZMod q) N) (depth o) o.vertices u →
      (query q h u).1 = (z : ZMod q).val ∧ (query q h u).2 ≤ c) :
    (∀ old, solveShift σ A α o N hr hp M p query old = z) ∧
      shiftCharge σ A α o N M p query ≤ shiftBudget σ A α o N r M p c := by
  let a := prepareRun A α o N M p query
  have hd : 0 < max 1 a.divisor := Nat.lt_of_succ_le (le_max_left _ _)
  have e := prepared_layout σ A α o N hr hp M p query z
    (fun q h hq u hf he => (hu q h hq u hf he).1) hd
  obtain ⟨he,hc⟩ := solve_spec σ A α o N hr hp M p query z c hz hu
  constructor
  · intro old
    have hs := generateBank_eq σ _ hd _ _ _ a.feed a.seed
      (prepared_width σ A α o N hr hp M p query) e.fits old
    exact (congrArg Prod.fst hs).trans he
  · obtain ⟨hb,hk,hl⟩ := Radix.PrimeTape.Shift.parameters n M p
    have hf := Radix.PrimeTape.Shift.fifth hb hk hl
    have ht := shift_transport σ A α o N M p query
    dsimp only [shiftBudget]
    omega

end DyadicRank.Cache.Slots.Deferred.Direct
