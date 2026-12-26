import MathProofs.DyadicRank.ProjectionReserve
import MathProofs.DyadicRank.PanelMeasured

/-! One sizing pass and one write, independent of the number of
moduli. Each oracle call reads the reserved size and runs the
projection without surveying the plan. The query reads the packed
left factors from the completed pass. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier Sieve
variable {n r : ℕ}

def oracle (o : Order (Fin n)) (w α M p : ℕ) (query : StoreQuery o)
    (v : Image n) (mem : Array (CellWord n))
    (g : Guide (tapeWidth n (depth o)) (depth o) o.vertices) (size : Word α) : Radix.Oracle :=
  fun q hp =>
    let b := WordSieve.bits n M p
    let B := MomentGrid.bits (side n) b
    let t := openSized B q w α v mem g size.val 0
    let z := query q hp t.1
    (z.1,t.2 + transfer α α + inputTraffic n b M p α + z.2)

def solve (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M p : ℕ) (query : StoreQuery o) :=
  let v := restore n (Arena.compile o N)
  let w := word n (Arena.entries N)
  let f := Deferred.save w o v
  let g := form A (depth o) o.vertices f.1
  let addr := ramWidth n (depth o) α
  let a := reserveTape addr (tapeWidth n (depth o)) (depth o) o.vertices f.1
  let z := Radix.generate σ (max 1 g.1) (Nat.lt_of_succ_le (le_max_left _ _))
    (WordSieve.bits n M p) (WordSieve.wide n M p) (WordSieve.bound n M p)
    (oracle o w addr M p query v a.1.1 a.1.2.1 a.2.1)
  (z.1,f.2+g.2+a.1.2.2+a.2.2+z.2)

def budget (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (r M p c : ℕ) :=
  let d := depth o
  let addr := ramWidth n d α
  let D := divisors d o.vertices (boards 0 o (restore n (Arena.compile o N)))
  let b := WordSieve.bits n M p
  let w := word n (Arena.entries N)
  let C := ramLimit n b w addr r d + transfer addr addr + inputTraffic n b M p addr + c
  saveFee n (Arena.entries N) r + productFee n A d o.vertices.length +
    writerFee n addr (tapeWidth n d) d (d*n*r) + reservationFee addr (tapeWidth n d) d +
    (Radix.requests (WordSieve.bound n M p)*C + setupColumns σ n D M p)

set_option maxHeartbeats 1000000 in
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
  let d := depth o
  let addr := ramWidth n d α
  let f := snapshot v.mem d o.vertices v.root
  let a := writeTape addr (tapeWidth n d) d o.vertices f
  let s := reserveTape addr (tapeWidth n d) d o.vertices f
  let u := oracle o w addr M p query v a.1 a.2.1 s.2.1
  let C := ramLimit n b w addr r d + transfer addr addr + inputTraffic n b M p addr + c
  have e := (compiled o N).1
  obtain ⟨ea,ec,_,hlo,hhi⟩ := reserveTape_spec e hr α
  have cp : a.2.2 ≤ writerFee n addr (tapeWidth n d) d (d*n*r) := by
    have hs := (space e.tree hr).1
    rw [length_eq] at hs
    exact (writeTape_spec addr f (snapshot_fits o v e)).2.2.2.trans_le (writerFee_mono _ _ _ _ hs)
  have hq (q : ℕ) (h : q.Prime) (hg : q.Coprime (divisors d o.vertices (boards 0 o v)))
      (hw : Nat.clog 2 q ≤ b) : (u q h).1 = (z : ZMod q).val ∧ (u q h).2 ≤ C := by
    let : Fact q.Prime := ⟨h⟩
    have hb : q ≤ 2^b := (Nat.le_pow_clog (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) hw)
    obtain ⟨hh,hf,ht⟩ := openSized_spec e hb w addr hr hg s.2.1.val 0 hlo hhi (Nat.zero_le _)
    obtain ⟨hv,hc⟩ := hu q h hb _ hf hh
    exact ⟨hv,Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right ht _) _) hc⟩
  obtain ⟨es,cs⟩ := save_spec o N hr hp
  obtain ⟨eg,cg⟩ := form_spec A e.tree
  obtain ⟨ez,cz⟩ := screened_le σ 0 e M p u z C hz hq
  simp only [solve,es,eg,ea]
  exact ⟨ez,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add cs cg) cp) ec.le) cz⟩

end DyadicRank.Cache.Slots.Deferred.Direct
