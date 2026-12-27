import MathProofs.DyadicRank.PrimeSpace
import MathProofs.DyadicRank.PrimeImage
import MathProofs.DyadicRank.OverlaySpace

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
open Radix.PrimeTape (generateLive unpriced)
open Radix.PrimeTape.Overlay (Layout room_le cell_lt)
variable {n r : ℕ}

/-- Return only the signed result. The arithmetic and workspace
calls are the same as those priced by solve. -/
def solveLive (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M p : ℕ) (query : StoreQuery o) : ℤ :=
  let a := prepareRun A α o N M p query
  (generateLive σ (max 1 a.divisor) (Nat.lt_of_succ_le (le_max_left _ _))
    (WordSieve.bits n M p) (WordSieve.wide n M p) (WordSieve.bound n M p)
    (unpriced a.feed) a.seed).1

/-- Keep the divisor as a separate parameter while identifying the
prepared run. Positivity is needed only to certify the screen. -/
def screenLayout (σ : PrimeTable.Screening) (D b k B : ℕ)
    (f : Radix.WorkingOracle Shared.Ram.Mem) (w : Shared.Ram.Mem) : Prop :=
  ∀ hd : 0 < D, Layout b k B (Radix.requests B) f w
    (σ.run D (Radix.requests B)).1 (Radix.certified σ D B hd)

def FitsOverlay (σ : PrimeTable.Screening) (n M p : ℕ) (a : Prepared) : Prop :=
  screenLayout σ (max 1 a.divisor) (WordSieve.bits n M p) (WordSieve.wide n M p)
    (WordSieve.bound n M p) a.feed a.seed

set_option maxHeartbeats 1600000 in
theorem prepared_layout (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M p : ℕ) (query : StoreQuery o) (z : ℤ)
    (hu : ∀ q (h : Nat.Prime q), q ≤ 2^WordSieve.bits n M p →
      ∀ t : Store (Fin n) (ZMod q) (depth o), Fits r (depth o) t →
      Holds (edge (ZMod q) N) (depth o) o.vertices t →
      (query q h t).1 = (z : ZMod q).val) :
    FitsOverlay σ n M p (prepareRun A α o N M p query) := by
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
  let t := Radix.requests R
  let qs := (σ.run D t).1
  let h := Radix.certified σ D R hd
  have ht : qs.length = t := by
    rw [show qs = moduli D R from (σ.spec D t).1]
    exact (moduli_spec D R hd).1
  have hk : b*t+1 ≤ k := Nat.succ_le_succ (Nat.mul_le_mul_left b (WordSieve.rounds_le n M p))
  obtain ⟨_,_,hc,hcut⟩ := prime_space σ e α M p hr query z hu
  have hl : Layout b k R t f w qs h := by
    refine ⟨ht,?_,(Nat.le_succ _).trans hk,?_⟩
    · intro i hi
      let q := Radix.PrimeTape.fetch (Radix.PrimeTape.pack b t qs h).data i
      have he : q.val = qs[i] :=
        (Radix.PrimeTape.fetch_eq (Radix.PrimeTape.pack_spec b qs h ht.le).1 i hi).2
      rw [← he]
      exact cell_lt q.property (hc i (hi.trans_eq ht)).2.2
    · intro i hi
      obtain ⟨_,_,hv,hm,_⟩ := hcut i hi
      have hu := hm.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (room_le hk i hi))
      exact ⟨hu,hv.lt.trans hu⟩
  have es := (save_spec o N hr hp).1
  have eg := (form_spec A e.tree).1
  have hmax : max 1 D = D := max_eq_right hd
  dsimp only [D,d,v,boards] at hmax
  simp only [FitsOverlay,prepareRun,prepareHost,es,eg,hmax]
  intro _
  exact hl

theorem solveLive_eq (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M p : ℕ) (query : StoreQuery o) (z : ℤ)
    (hu : ∀ q (h : Nat.Prime q), q ≤ 2^WordSieve.bits n M p →
      ∀ t : Store (Fin n) (ZMod q) (depth o), Fits r (depth o) t →
      Holds (edge (ZMod q) N) (depth o) o.vertices t →
      (query q h t).1 = (z : ZMod q).val) :
    solveLive σ A α o N M p query = (solve σ A α o N M p query).1 := by
  let a := prepareRun A α o N M p query
  have hd : 0 < max 1 a.divisor := Nat.lt_of_succ_le (le_max_left _ _)
  have hl := prepared_layout σ A α o N hr hp M p query z hu hd
  exact (Radix.PrimeTape.generateLive_eq σ _ hd _ _ _ a.feed a.seed hl.fits).1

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
