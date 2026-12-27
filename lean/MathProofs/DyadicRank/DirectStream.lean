import MathProofs.DyadicRank.ProjectionReuse
import MathProofs.DyadicRank.PrimeLoop
import MathProofs.DyadicRank.WorkspaceInit
import MathProofs.DyadicRank.PanelMeasured

/-! One sizing pass, one write and one initialization per signed run.
Each query consumes the current left factors before the reverse
prime cursor passes the workspace to the next modulus. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier Sieve
open Shared.Ram (Mem)
variable {n r : ℕ}

def queryResult {o : Order (Fin n)} (α M p : ℕ) (query : StoreQuery o)
    (q : ℕ) (hp : q.Prime) (t : Store (Fin n) (ZMod q) (depth o) × ℕ) :=
  let z := query q hp t.1
  (z.1,t.2 + inputTraffic n (WordSieve.bits n M p) M p α + z.2)

def oracle (o : Order (Fin n)) (w α M p : ℕ) (query : StoreQuery o)
    (v : Image n) (mem : Array (CellWord n))
    (g : Guide (tapeWidth n (depth o)) (depth o) o.vertices) : Radix.WorkingOracle Mem :=
  fun q hp a =>
    let B := MomentGrid.bits (side n) (WordSieve.bits n M p)
    let t := liveOpen B q w α v mem g a
    (queryResult α M p query q hp t.1,t.2)

def modelOracle (o : Order (Fin n)) (w α M p : ℕ) (query : StoreQuery o)
    (v : Image n) (mem : Array (CellWord n))
    (g : Guide (tapeWidth n (depth o)) (depth o) o.vertices) : Radix.Oracle :=
  fun q hp =>
    let B := MomentGrid.bits (side n) (WordSieve.bits n M p)
    queryResult α M p query q hp (modelOpen B q w α v mem g)

theorem oracle_refines {o : Order (Fin n)} {N : Input n} {v : Image n} (e : Ready o N v)
    (w α M p : ℕ) (query : StoreQuery o) (size : ℕ) :
    let d := depth o
    let u := writeTape α (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
    required u.1 u.2.1 ≤ size →
      Radix.Refines (fun a : Mem => a.size = size) (oracle o w α M p query v u.1 u.2.1)
        (modelOracle o w α M p query v u.1 u.2.1) := by
  intro d u hs q hp a ha
  let B := MomentGrid.bits (side n) (WordSieve.bits n M p)
  obtain ⟨he,hz⟩ := liveOpen_eq e B q w α a (hs.trans_eq ha.symm)
  exact ⟨congrArg (queryResult α M p query q hp) he,hz.trans ha⟩

/-- Both prime loops start from the same exclusion product, tape
reader and initialized workspace. The cost is for preparation only. -/
structure Prepared where
  divisor : ℕ
  feed : Radix.WorkingOracle Mem
  seed : Mem
  cost : ℕ

/-- Selection, the exclusion product and workspace setup are independent
of the number and weights of the queries at a prime. -/
structure HostStage (o : Order (Fin n)) where
  divisor : ℕ
  image : Image n
  counts : Array (CellWord n)
  directory : Guide (tapeWidth n (depth o)) (depth o) o.vertices
  seed : Mem
  cost : ℕ

def prepareHost (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M p : ℕ) : HostStage o :=
  let v := restore n (Arena.compile o N)
  let w := word n (Arena.entries N)
  let f := Deferred.save w o v
  let g := form A (depth o) o.vertices f.1
  let addr := ramWidth n (depth o) α
  let a := reserveTape addr (tapeWidth n (depth o)) (depth o) o.vertices f.1
  let init := seedWorkspace (MomentGrid.bits (side n) (WordSieve.bits n M p)) a.2.1
  ⟨g.1,v,a.1.1,a.1.2.1,init.1,f.2+g.2+a.1.2.2+a.2.2+init.2⟩

def prepareRun (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M p : ℕ) (query : StoreQuery o) : Prepared :=
  let a := prepareHost A α o N M p
  let f := oracle o (word n (Arena.entries N)) (ramWidth n (depth o) α) M p query
    a.image a.counts a.directory
  ⟨a.divisor,f,a.seed,a.cost⟩

def solve (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M p : ℕ) (query : StoreQuery o) :=
  let a := prepareRun A α o N M p query
  let z := Radix.PrimeTape.generateTape σ (max 1 a.divisor) (Nat.lt_of_succ_le (le_max_left _ _))
    (WordSieve.bits n M p) (WordSieve.wide n M p) (WordSieve.bound n M p)
    a.feed a.seed
  (z.1.1,a.cost+z.1.2)

def hostBudget (A α : ℕ) (o : Order (Fin n)) (N : Input n) (r M p : ℕ) :=
  let d := depth o
  let addr := ramWidth n d α
  let b := WordSieve.bits n M p
  saveFee n (Arena.entries N) r + productFee n A d o.vertices.length +
    writerFee n addr (tapeWidth n d) d (d*n*r) + reservationFee addr (tapeWidth n d) d +
    fillFee (MomentGrid.bits (side n) b) addr (d*n*r+Shared.capacity n r)

def budget (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (r M p c : ℕ) :=
  let d := depth o
  let addr := ramWidth n d α
  let D := divisors d o.vertices (boards 0 o (restore n (Arena.compile o N)))
  let b := WordSieve.bits n M p
  let w := word n (Arena.entries N)
  let C := opening n b w addr r d + inputTraffic n b M p addr + c
  hostBudget A α o N r M p +
    (Radix.requests (WordSieve.bound n M p)*C + setupColumns σ n D M p +
      Radix.PrimeTape.fee b (Radix.requests (WordSieve.bound n M p)))

set_option maxHeartbeats 1000000 in
theorem prepareHost_spec (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r) (M p : ℕ) :
    let v := restore n (Arena.compile o N)
    let d := depth o
    let u := writeTape (ramWidth n d α) (tapeWidth n d) d o.vertices
      (snapshot v.mem d o.vertices v.root)
    let a := prepareHost A α o N M p
    a.divisor = divisors d o.vertices (boards 0 o v) ∧ a.image = v ∧
      a.counts = u.1 ∧ a.directory = u.2.1 ∧ required u.1 u.2.1 ≤ a.seed.size ∧
      a.seed.size ≤ d*n*r+Shared.capacity n r ∧ a.cost ≤ hostBudget A α o N r M p := by
  let v := restore n (Arena.compile o N)
  let b := WordSieve.bits n M p
  let w := word n (Arena.entries N)
  let d := depth o
  let addr := ramWidth n d α
  let f := snapshot v.mem d o.vertices v.root
  let a := writeTape addr (tapeWidth n d) d o.vertices f
  let s := reserveTape addr (tapeWidth n d) d o.vertices f
  let B := MomentGrid.bits (side n) b
  have e := (compiled o N).1
  obtain ⟨ea,ec,_,hlo,hhi⟩ := reserveTape_spec e hr α
  have cp : a.2.2 ≤ writerFee n addr (tapeWidth n d) d (d*n*r) := by
    have hs := (space e.tree hr).1
    rw [length_eq] at hs
    exact (writeTape_spec addr f (snapshot_fits o v e)).2.2.2.trans_le (writerFee_mono _ _ _ _ hs)
  obtain ⟨es,cs⟩ := save_spec o N hr hp
  obtain ⟨eg,cg⟩ := form_spec A e.tree
  obtain ⟨hi,_,hf⟩ := seedWorkspace_spec B s.2.1
  have cf : (seedWorkspace B s.2.1).2 ≤ fillFee B addr (d*n*r+Shared.capacity n r) :=
    hf.trans_le (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hhi) _) _)
  have hprep := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add cs cg) cp) ec.le) cf
  refine ⟨?_,rfl,?_,?_,?_,?_,?_⟩
  · simp only [prepareHost,es,eg,boards]
  · simp only [prepareHost,es,ea]
  · simp only [prepareHost,es,ea]
  · simp only [prepareHost,es]
    exact hlo.trans_eq hi.symm
  · simp only [prepareHost,es]
    exact hi.trans_le hhi
  · simp only [prepareHost,es,ea]
    exact hprep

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
  let u := modelOracle o w addr M p query v a.1 a.2.1
  let C := opening n b w addr r d + inputTraffic n b M p addr + c
  have e := (compiled o N).1
  have hq (q : ℕ) (h : q.Prime) (hg : q.Coprime (divisors d o.vertices (boards 0 o v)))
      (hw : Nat.clog 2 q ≤ b) : (u q h).1 = (z : ZMod q).val ∧ (u q h).2 ≤ C := by
    let : Fact q.Prime := ⟨h⟩
    have hb : q ≤ 2^b := (Nat.le_pow_clog (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) hw)
    obtain ⟨hh,hf,ht⟩ := modelOpen_spec e hb w addr hr hg
    obtain ⟨hv,hc⟩ := hu q h hb _ hf hh
    exact ⟨hv,Nat.add_le_add (Nat.add_le_add_right ht _) hc⟩
  obtain ⟨eg,ev,ea,ej,hlo,_,hprep⟩ := prepareHost_spec A α o N hr hp M p
  obtain ⟨ez,cz⟩ := screened_le σ 0 e M p u z C hz hq
  let D := divisors d o.vertices (boards 0 o v)
  let seed := (prepareHost A α o N M p).seed
  have hwork := oracle_refines e w addr M p query seed.size hlo
  have he := (Radix.PrimeTape.generateTape_spec σ (max 1 D) (Nat.lt_of_succ_le (le_max_left _ _))
    b (WordSieve.wide n M p) (WordSieve.bound n M p) hwork (w := seed) rfl).1
  simp only [solve,prepareRun,eg,ev,ea,ej]
  exact ⟨(congrArg Prod.fst he).trans ez,
    Nat.add_le_add hprep ((congrArg Prod.snd he).trans_le (Nat.add_le_add_right cz _))⟩

end DyadicRank.Cache.Slots.Deferred.Direct
