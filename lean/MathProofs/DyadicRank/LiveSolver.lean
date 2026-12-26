import MathProofs.DyadicRank.PrimeSpace
import MathProofs.DyadicRank.PrimeImage

/-! Use the bounded prime controller in the signed solver. The charged
solver remains the specification of the cost, so its counters never
have to be read by the data path. -/
noncomputable section
namespace DyadicRank.Radix.PrimeTape
variable {W : Type}

def generateLive (σ : PrimeTable.Screening) (D : ℕ) (hd : 0 < D) (b k B : ℕ)
    (ask : Query W) (w : W) :=
  let qs := (σ.run D (requests B)).1
  let s := sweepLive b k B (requests B) ask w qs (certified σ D B hd)
  ((Wide.finish k B s.value.val).1,s.work)

theorem generateLive_eq (σ : PrimeTable.Screening) (D : ℕ) (hd : 0 < D) (b k B : ℕ)
    (f : WorkingOracle W) (w : W)
    (hf : fitsCuts b k B (requests B) f w (σ.run D (requests B)).1 (certified σ D B hd)) :
    let s := generateLive σ D hd b k B (unpriced f) w
    let z := generateTape σ D hd b k B f w
    s.1 = z.1.1 ∧ s.2 = z.2 := by
  have ht : (σ.run D (requests B)).1.length = requests B := by
    rw [(σ.spec D _).1]
    exact (moduli_spec D B hd).1
  obtain ⟨_,_,hx,hw,_⟩ := sweepLive_spec ht hf
  exact ⟨congrArg (fun x => (Wide.finish k B x).1) hx,hw⟩

end DyadicRank.Radix.PrimeTape

namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier
open Radix.PrimeTape (fitsCuts generateLive unpriced)
variable {n r : ℕ}

/-- Return only the signed result. The arithmetic and workspace
calls are the same as those priced by solve. -/
def solveLive (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M p : ℕ) (query : StoreQuery o) : ℤ :=
  let a := prepareRun A α o N M p query
  (generateLive σ (max 1 a.divisor) (Nat.lt_of_succ_le (le_max_left _ _))
    (WordSieve.bits n M p) (WordSieve.wide n M p) (WordSieve.bound n M p)
    (unpriced a.feed) a.seed).1

set_option maxHeartbeats 1200000 in
theorem solveLive_eq (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M p : ℕ) (query : StoreQuery o) (z : ℤ)
    (hu : ∀ q (h : Nat.Prime q), q ≤ 2^WordSieve.bits n M p →
      ∀ t : Store (Fin n) (ZMod q) (depth o), Fits r (depth o) t →
      Holds (edge (ZMod q) N) (depth o) o.vertices t →
      (query q h t).1 = (z : ZMod q).val) :
    solveLive σ A α o N M p query = (solve σ A α o N M p query).1 := by
  let v := restore n (Arena.compile o N)
  let d := depth o
  let D := divisors d o.vertices (boards 0 o v)
  let b := WordSieve.bits n M p
  let k := WordSieve.wide n M p
  let R := WordSieve.bound n M p
  let addr := ramWidth n d α
  let s := reserveTape addr (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
  let w := (seedWorkspace (MomentGrid.bits (side n) b) s.2.1).1
  let f := oracle o (word n (Arena.entries N)) addr M p query v s.1.1 s.1.2.1
  have e := (compiled o N).1
  have hd : 0 < D := (capture_bounds 0 e.tree).1
  have hc := (prime_space σ e α M p hr query z hu).2.2.2
  have hf : fitsCuts b k R (Radix.requests R) f w (σ.run D (Radix.requests R)).1
      (Radix.certified σ D R hd) := by
    intro i hi
    obtain ⟨_,_,hv,hm,hw⟩ := hc i hi
    exact ⟨hm.trans_le hw,hv.lt.trans (hm.trans_le hw)⟩
  have he := (Radix.PrimeTape.generateLive_eq σ D hd b k R f w hf).1
  have es := (save_spec o N hr hp).1
  have eg := (form_spec A e.tree).1
  have hmax : max 1 D = D := max_eq_right hd
  dsimp only [D,d,v,boards] at hmax
  simp only [solveLive,solve,prepareRun,es,eg,hmax]
  exact he

/-- The value is produced by the register loop. The second projection
of the reference run accounts for the corresponding schedule. -/
theorem solveLive_spec (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M p : ℕ) (query : StoreQuery o) (z : ℤ) (c : ℕ) (hz : |z| ≤ (WordSieve.bound n M p : ℤ))
    (hu : ∀ q (h : Nat.Prime q), q ≤ 2^WordSieve.bits n M p →
      ∀ t : Store (Fin n) (ZMod q) (depth o), Fits r (depth o) t →
      Holds (edge (ZMod q) N) (depth o) o.vertices t →
      (query q h t).1 = (z : ZMod q).val ∧ (query q h t).2 ≤ c) :
    solveLive σ A α o N M p query = z ∧
    (solve σ A α o N M p query).2 ≤ budget σ A α o N r M p c := by
  rw [solveLive_eq σ A α o N hr hp M p query z (fun q h hq u hf he => (hu q h hq u hf he).1)]
  exact solve_spec σ A α o N hr hp M p query z c hz hu

end DyadicRank.Cache.Slots.Deferred.Direct
