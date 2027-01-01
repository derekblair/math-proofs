import MathProofs.DyadicRank.LiveSolver

/-! Run the signed solver with the unread primes inside the CRT
payload. The original solver still specifies the reference charge. -/
noncomputable section
namespace DyadicRank.Radix.PrimeTape.Overlay
open Arena Cache.Slots.Deferred
variable {W : Type} {b k B t : ℕ} {f : WorkingOracle W} {w : W}
    {qs : List ℕ} {h : ∀ q ∈ qs, q.Prime}

theorem start_word (e : Layout b k B t f w qs h) :
    Returns b B (cursorWidth t) (unpriced f) (narrow (cursorWidth t) t).val
      (seed b k t w qs) (sweepLive b k B t (unpriced f) w qs h) := by
  have ht : t < 2^cursorWidth t := Nat.le_pow_clog (by decide : 1 < 2) (t+1)
  rw [narrow_ok _ _ ht]
  exact sweep e

theorem start_safe (e : Layout b k B t f w qs h) :
    Safe b B (cursorWidth t) (unpriced f) (narrow (cursorWidth t) t).val (seed b k t w qs) := by
  obtain ⟨hs,_⟩ := start_word e
  exact hs

/-- The list goes to the writer only. Its length comes from the
request, so the cursor needs no traversal to initialize it. -/
def execute (e : Layout b k B t f w qs h) :=
  runWord b B (unpriced f) (narrow (cursorWidth t) t) (seed b k t w qs) (start_safe e)

theorem execute_eq (e : Layout b k B t f w qs h) :
    execute e = sweepLive b k B t (unpriced f) w qs h := by
  obtain ⟨_,he⟩ := start_word e
  exact he

end DyadicRank.Radix.PrimeTape.Overlay

namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier
open Radix.PrimeTape.Overlay (execute_eq controller_bits)
variable {n r : ℕ}

/-- The caller supplies a proof of the width invariant. The prepared
data, including the workspace, are shared with solveLive. -/
def solveOverlay (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M p : ℕ) (query : StoreQuery o) (e : FitsOverlay σ n M p (prepareRun A α o N M p query)) :=
  let a := prepareRun A α o N M p query
  let hd : 0 < max 1 a.divisor := Nat.lt_of_succ_le (le_max_left _ _)
  let s := Radix.PrimeTape.Overlay.execute (e hd)
  (Wide.finish (WordSieve.wide n M p) (WordSieve.bound n M p) s.value.val).1

theorem solveOverlay_eq (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M p : ℕ) (query : StoreQuery o) (e : FitsOverlay σ n M p (prepareRun A α o N M p query)) :
    solveOverlay σ A α o N M p query e = solveLive σ A α o N M p query := by
  let a := prepareRun A α o N M p query
  have hd : 0 < max 1 a.divisor := Nat.lt_of_succ_le (le_max_left _ _)
  let k := WordSieve.wide n M p
  let B := WordSieve.bound n M p
  exact congrArg (fun s : Radix.PrimeTape.Live Shared.Ram.Mem (cursorWidth (Radix.requests B)) k =>
    (Wide.finish k B s.value.val).1) (execute_eq (e hd))

/-- The hypotheses of the signed query yield the layout certificate.
The storage subtotal covers the prime data and controller between calls.
The budget bounds the separate reference schedule. -/
theorem solveOverlay_spec (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M p : ℕ) (query : StoreQuery o) (z : ℤ) (c : ℕ) (hz : |z| ≤ (WordSieve.bound n M p : ℤ))
    (hu : ∀ q (h : Nat.Prime q), q ≤ 2^WordSieve.bits n M p →
      ∀ t : Store (Fin n) (ZMod q) (depth o), Fits r (depth o) t →
      Holds (edge (ZMod q) N) (depth o) o.vertices t →
      (query q h t).1 = (z : ZMod q).val ∧ (query q h t).2 ≤ c) :
    let t := Radix.requests (WordSieve.bound n M p)
    let k := WordSieve.wide n M p
    ∃ e : FitsOverlay σ n M p (prepareRun A α o N M p query),
      solveOverlay σ A α o N M p query e = z ∧ cursorWidth t + 2*k ≤ 3*k ∧
      (solve σ A α o N M p query).2 ≤ budget σ A α o N r M p c := by
  let a := prepareRun A α o N M p query
  have hd : 0 < max 1 a.divisor := Nat.lt_of_succ_le (le_max_left _ _)
  have e := prepared_layout σ A α o N hr hp M p query z (fun q h hq u hf he => (hu q h hq u hf he).1)
  obtain ⟨he,hc⟩ := solveLive_spec σ A α o N hr hp M p query z c hz hu
  exact ⟨e,(solveOverlay_eq σ A α o N M p query e).trans he,(controller_bits (e hd)).1,hc⟩

end DyadicRank.Cache.Slots.Deferred.Direct
