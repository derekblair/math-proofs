import MathProofs.DyadicRank.DeferredOpen
import MathProofs.DyadicRank.DeferredSpace
import MathProofs.DyadicRank.PanelMeasured

/-! One count archive, one exclusion product, one opening per output
prime. The integer-table archive occurs only in the proof and bound. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred
open Arena Route Sparse Hier Sieve
variable {n r : ℕ}

def withCounts (o : Order (Fin n)) (w α M p : ℕ) (query : StoreQuery o)
    (v : Image n) (a : PackedCounts (depth o) o.vertices) : Radix.Oracle :=
  fun q hp =>
    letI : Fact q.Prime := ⟨hp⟩
    let b := WordSieve.bits n M p
    let t := openTree b q w α v (depth o) o.vertices v.root (readCounts a)
    let z := query q hp t.1
    (z.1,passFee n α (depth o) a.data.size+t.2+inputTraffic n b M p α+z.2)

def solve (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M p : ℕ) (query : StoreQuery o) :=
  let v := restore n (Arena.compile o N)
  let w := word n (Arena.entries N)
  let f := save w o v
  let g := form A (depth o) o.vertices f.1
  let a := writeCounts (depth o) o.vertices f.1
  let z := Radix.generate σ (max 1 g.1) (Nat.lt_of_succ_le (le_max_left _ _))
    (WordSieve.bits n M p) (WordSieve.wide n M p) (WordSieve.bound n M p)
    (withCounts o w α M p query v a)
  (z.1,f.2+g.2+passFee n α (depth o) a.data.size+z.2)

def budget (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (r M p c : ℕ) :=
  let D := divisors (depth o) o.vertices (boards 0 o (restore n (Arena.compile o N)))
  let b := WordSieve.bits n M p
  let w := word n (Arena.entries N)
  let P := passFee n α (depth o) (depth o*n*r)
  let C := P + openFee n b w α r (depth o) n + inputTraffic n b M p α + c
  saveFee n (Arena.entries N) r + productFee n A (depth o) o.vertices.length + P +
    (Radix.requests (WordSieve.bound n M p)*C + setupColumns σ n D M p)

set_option maxHeartbeats 800000 in
theorem solve_spec (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M p : ℕ) (query : StoreQuery o) (z : ℤ) (c : ℕ) (hz : |z| ≤ (WordSieve.bound n M p : ℤ))
    (hu : ∀ q (h : Nat.Prime q), q ≤ 2^WordSieve.bits n M p →
      ∀ t : Store (Fin n) (ZMod q) (depth o), Fits r (depth o) t →
      Holds (edge (ZMod q) N) (depth o) o.vertices t →
      (query q h t).1 = (z : ZMod q).val ∧ (query q h t).2 ≤ c) :
    (solve σ A α o N M p query).1 = z ∧
    (solve σ A α o N M p query).2 ≤ budget σ A α o N r M p c := by
  let v := restore n (Arena.compile o N)
  let b := WordSieve.bits n M p
  let w := word n (Arena.entries N)
  let f := snapshot v.mem (depth o) o.vertices v.root
  let a := writeCounts (depth o) o.vertices f
  let u := withCounts o w α M p query v a
  let P := passFee n α (depth o) (depth o*n*r)
  let C := P + openFee n b w α r (depth o) n + inputTraffic n b M p α + c
  have e := (compiled o N).1
  have cp : passFee n α (depth o) a.data.size ≤ P := by
    have hs := (space e.tree hr).1
    rw [length_eq] at hs
    exact passFee_mono _ _ _ ((dataSize _ _ f).trans_le hs)
  have hq (q : ℕ) (h : q.Prime) (hg : q.Coprime (divisors (depth o) o.vertices (boards 0 o v)))
      (hw : Nat.clog 2 q ≤ b) : (u q h).1 = (z : ZMod q).val ∧ (u q h).2 ≤ C := by
    letI : Fact q.Prime := ⟨h⟩
    have hb : q ≤ 2^b := (Nat.le_pow_clog (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) hw)
    obtain ⟨he,hf,ht⟩ := openSnapshot_spec e hb w α hr hg
    obtain ⟨hv,hc⟩ := hu q h hb _ hf he
    dsimp only [u,withCounts,a]
    rw [readCounts_writeCounts]
    exact ⟨hv,Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add cp ht) _) hc⟩
  obtain ⟨es,cs⟩ := save_spec o N hr hp
  obtain ⟨eg,cg⟩ := form_spec A e.tree
  obtain ⟨ez,cz⟩ := screened_le σ 0 e M p u z C hz hq
  simp only [solve,es,eg]
  exact ⟨ez,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add cs cg) cp) cz⟩

end DyadicRank.Cache.Slots.Deferred
