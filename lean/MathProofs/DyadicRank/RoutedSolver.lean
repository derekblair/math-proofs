import MathProofs.DyadicRank.OverlayRate
import MathProofs.DyadicRank.LiveSolver

/-! Apply the routed ports to the prepared signed run. The unpriced
driver computes the answer. The separate schedule observer combines
the common workspace charge with exactly one delivery method. -/
noncomputable section
namespace DyadicRank.Radix.PrimeTape.Overlay
open Arena
variable {W : Type} {b k B t : ℕ} {f : WorkingOracle W} {w : W}
    {qs : List ℕ} {h : ∀ q ∈ qs, q.Prime}

def runRouted (e : Layout b k B t f w qs h) (hk : 0 < k) : Word k × W :=
  drive b B (unpriced f) (beginPort b k w qs).1 ⟨_,_,(travel_full e hk).1⟩

theorem runRouted_eq (e : Layout b k B t f w qs h) (hk : 0 < k) :
    let v := sweepLive b k B t (unpriced f) w qs h
    runRouted e hk = (v.value,v.work) :=
  drive_eq (travel_full e hk).1 ⟨_,_,(travel_full e hk).1⟩

theorem tape_charge (σ : PrimeTable.Screening) (D : ℕ) (hd : 0 < D)
    (b k B : ℕ) (f : WorkingOracle W) (w : W) :
    (generateTape σ D hd b k B f w).1.2 =
      (generateWith σ D hd b k B f w).1.2 + PrimeTape.fee b (requests B) := by
  have ht : (σ.run D (requests B)).1.length = requests B := by
    rw [(σ.spec D _).1]
    exact (moduli_spec D B hd).1
  have he := PrimeTape.sweep_eq b k B (requests B) f w _ (certified σ D B hd) ht
  simp only [generateTape,generateWith,he]

end DyadicRank.Radix.PrimeTape.Overlay

namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier
open Radix.PrimeTape.Overlay (runRouted runRouted_eq units priced boundary_bits tape_charge)
variable {n r : ℕ}

def solveRouted (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M p : ℕ) (query : StoreQuery o) (e : FitsOverlay σ n M p (prepareRun A α o N M p query)) :=
  let a := prepareRun A α o N M p query
  let hd : 0 < max 1 a.divisor := Nat.lt_of_succ_le (le_max_left _ _)
  let s := runRouted (e hd) (Nat.succ_pos _)
  (Wide.finish (WordSieve.wide n M p) (WordSieve.bound n M p) s.1.val).1

/-- The common charge comes from the streamed workspace schedule.
The observer is separate from the data path. -/
def routedCharge (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M p : ℕ) (query : StoreQuery o) :=
  let a := prepareRun A α o N M p query
  let hd : 0 < max 1 a.divisor := Nat.lt_of_succ_le (le_max_left _ _)
  let b := WordSieve.bits n M p
  let k := WordSieve.wide n M p
  let B := WordSieve.bound n M p
  a.cost+(Radix.generateWith σ (max 1 a.divisor) hd b k B a.feed a.seed).1.2 +
    units b k (Radix.requests B)

theorem solveRouted_eq (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M p : ℕ) (query : StoreQuery o) (e : FitsOverlay σ n M p (prepareRun A α o N M p query)) :
    solveRouted σ A α o N M p query e = solveLive σ A α o N M p query := by
  let a := prepareRun A α o N M p query
  have hd : 0 < max 1 a.divisor := Nat.lt_of_succ_le (le_max_left _ _)
  let k := WordSieve.wide n M p
  let B := WordSieve.bound n M p
  exact congrArg (fun s : Word k × Shared.Ram.Mem => (Wide.finish k B s.1.val).1)
    (runRouted_eq (e hd) (Nat.succ_pos _))

theorem replace_transport (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M p : ℕ) (query : StoreQuery o) :
    let b := WordSieve.bits n M p
    let k := WordSieve.wide n M p
    let t := Radix.requests (WordSieve.bound n M p)
    routedCharge σ A α o N M p query + Radix.PrimeTape.fee b t =
      (solve σ A α o N M p query).2 + units b k t := by
  simp only [routedCharge,solve,tape_charge]
  ring

set_option maxHeartbeats 800000 in
theorem solveRouted_spec (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M p : ℕ) (query : StoreQuery o) (z : ℤ) (c : ℕ) (hz : |z| ≤ (WordSieve.bound n M p : ℤ))
    (hu : ∀ q (h : Nat.Prime q), q ≤ 2^WordSieve.bits n M p →
      ∀ u : Store (Fin n) (ZMod q) (depth o), Fits r (depth o) u →
      Holds (edge (ZMod q) N) (depth o) o.vertices u →
      (query q h u).1 = (z : ZMod q).val ∧ (query q h u).2 ≤ c) :
    let b := WordSieve.bits n M p
    let k := WordSieve.wide n M p
    let t := Radix.requests (WordSieve.bound n M p)
    ∃ e : FitsOverlay σ n M p (prepareRun A α o N M p query),
      solveRouted σ A α o N M p query e = z ∧ cursorWidth k + 2*k ≤ 3*k ∧
      routedCharge σ A α o N M p query ≤
        budget σ A α o N r M p c - Radix.PrimeTape.fee b t + (2*t+1)*Radix.fee b k := by
  intro b k t
  have e := prepared_layout σ A α o N hr hp M p query z (fun q h hq u hf he => (hu q h hq u hf he).1)
  obtain ⟨he,hc⟩ := solveLive_spec σ A α o N hr hp M p query z c hz hu
  refine ⟨e,(solveRouted_eq σ A α o N M p query e).trans he,boundary_bits k,?_⟩
  have hcost := (replace_transport σ A α o N M p query).trans_le
    (Nat.add_le_add hc (priced n M p t))
  dsimp only [b,k,t] at hcost ⊢
  omega

end DyadicRank.Cache.Slots.Deferred.Direct
