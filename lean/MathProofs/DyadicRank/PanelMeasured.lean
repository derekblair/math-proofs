import MathProofs.DyadicRank.PanelResident
import MathProofs.DyadicRank.PanelInputs
import MathProofs.DyadicRank.PanelPipeline

/-! From the raw lists through signed reconstruction. Each query
receives one decoded tree per prime. The two public queries include
path construction and the tallied schoolbook traversal. -/
noncomputable section
namespace DyadicRank.Cache.Slots
open Arena Route Sparse Hier Sieve
variable {n r p : ℕ}

abbrev StoreQuery (o : Order (Fin n)) :=
  (q : ℕ) → q.Prime → Store (Fin n) (ZMod q) (depth o) → ℕ × ℕ

/-- Read each original sign and magnitude and write its residue once. -/
def inputTraffic (n b M p α : ℕ) :=
  (2+p)*n*(transfer α (Nat.clog 2 (M+1)+1) + transfer α b)

def withBoards (o : Order (Fin n)) (w α M p : ℕ) (query : StoreQuery o)
    (v : Image n) (f : Tree (depth o) o.vertices) : Radix.Oracle :=
  fun q hp =>
    letI : Fact q.Prime := ⟨hp⟩
    let b := WordSieve.bits n M p
    let t := decodeTree b q w α v (depth o) o.vertices v.root f
    let z := query q hp t.1
    (z.1,t.2+inputTraffic n b M p α+z.2)

def runOpened (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M p : ℕ) (query : StoreQuery o) :=
  pipeline σ A α o N M p (withBoards o (word n (Arena.entries N)) α M p query)

def measuredBudget (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (r M p c : ℕ) :=
  let D := divisors (depth o) o.vertices (boards α o (restore n (Arena.compile o N)))
  let b := WordSieve.bits n M p
  let w := word n (Arena.entries N)
  let C := opening n b w α r (depth o) n + inputTraffic n b M p α + c
  preparation A α o N r +
    (Radix.requests (WordSieve.bound n M p)*C + setupColumns σ n D M p)

theorem runOpened_spec (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M p : ℕ) (query : StoreQuery o) (z : ℤ) (c : ℕ) (hz : |z| ≤ (WordSieve.bound n M p : ℤ))
    (hu : ∀ q (h : Nat.Prime q), q ≤ 2^WordSieve.bits n M p →
      ∀ t : Store (Fin n) (ZMod q) (depth o), Fits r (depth o) t →
      Holds (edge (ZMod q) N) (depth o) o.vertices t →
      (query q h t).1 = (z : ZMod q).val ∧ (query q h t).2 ≤ c) :
    (runOpened σ A α o N M p query).1 = z ∧
    (runOpened σ A α o N M p query).2 ≤ measuredBudget σ A α o N r M p c := by
  let b := WordSieve.bits n M p
  let w := word n (Arena.entries N)
  refine pipeline_le σ A α o N hr hp M p (withBoards o w α M p query) z
    (opening n b w α r (depth o) n + inputTraffic n b M p α + c) hz ?_
  dsimp only
  intro q h hg hw
  letI : Fact q.Prime := ⟨h⟩
  have hb : q ≤ 2^b := (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) hw)
  obtain ⟨he,hf,ht⟩ := decodeBoards_spec (compiled o N).1 hb w α hr hg
  obtain ⟨hv,hc⟩ := hu q h hb _ hf he
  exact ⟨hv,Nat.add_le_add (Nat.add_le_add_right ht _) hc⟩

def measuredPaths (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (diag : Bool) (M : ℕ) (ks : List (Weights (Fin n))) (u z : Weight (Fin n)) :=
  let m := internal ks
  runOpened σ A α o N M m fun q hp t =>
    letI : Fact q.Prime := ⟨hp⟩
    WordSieve.pathStore (WordSieve.bits n M m) M o t diag ks u z

theorem measuredPaths_spec (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (diag : Bool) (M : ℕ) (ks : List (Weights (Fin n))) (u z : Weight (Fin n))
    (hu : small M u) (hz : small M z) (hk : ∀ ws ∈ ks, ∀ f ∈ ws, small M f) :
    let m := internal ks
    let t := measuredPaths σ A α o N diag M ks u z
    t.1 = masked diag N ks u z ∧
    t.2 ≤ measuredBudget σ A α o N r M m
      (WordSieve.pathColumns n (depth o) (WordSieve.bits n M m) M r m ks.length) := by
  have hb := masked_bound diag N ks u z M hu hz hk
  rw [Fintype.card_fin] at hb
  dsimp only [measuredPaths]
  apply runOpened_spec σ A α o N hr hp M (internal ks) _ (masked diag N ks u z) _ hb
  intro q h hq t ht he
  letI : Fact q.Prime := ⟨h⟩
  exact WordSieve.pathStore_spec (o := o) _ M hq t ht hp he diag ks u z hu hz hk

def measuredInject (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M : ℕ) (u z : Weight (Fin n)) (w : Fin p → Weight (Fin n)) :=
  runOpened σ A α o N M p fun q hp t =>
    letI : Fact q.Prime := ⟨hp⟩
    let b := WordSieve.bits n M p
    let a := WordSieve.injectStore b M o t u z w
    (a.1,a.2+WordSieve.sieveTransfers n p * transfer α b)

def injectionBudget (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (r M p : ℕ) :=
  let b := WordSieve.bits n M p
  measuredBudget σ A α o N r M p
    (WordSieve.columns b n M p + WordSieve.injectionLeaves n (depth o) b r p +
      3*overheadCost n p * transfer α b)

theorem measuredInject_spec (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (hn : ∀ x, x ∉ N x) (M : ℕ) (u z : Weight (Fin n)) (w : Fin p → Weight (Fin n))
    (hm : 1 ≤ M) (hu : small M u) (hz : small M z) (hw : ∀ i, small M (w i)) :
    let t := measuredInject σ A α o N M u z w
    t.1 = labeled o N 0 M u z w ∧ t.2 ≤ injectionBudget σ A α o N r M p := by
  have hb := WordSieve.radius o N hn M u z w hm hu hz hw
  rw [Fintype.card_fin] at hb
  dsimp only [measuredInject,injectionBudget]
  rw [← WordSieve.target_eq o N 0 M u z w hm hu hz hw]
  apply runOpened_spec σ A α o N hr hp M p _ _ _ hb
  intro q h hq t ht he
  letI : Fact q.Prime := ⟨h⟩
  obtain ⟨ha,hc⟩ := WordSieve.injectStore_spec (o := o) _ M hq t ht hp he u z w hu hz hw
  exact ⟨ha,Nat.add_le_add hc (Nat.mul_le_mul_right _ (WordSieve.sieveTransfers_le n p))⟩

def measuredCopies (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n) (p : ℕ) :=
  let z := measuredInject σ A α o N 1 (fun _ => 1) (fun _ => 1) (fun _ : Fin p => fun _ => 1)
  let y := Bits.divide (Nat.clog 2 (2*p.factorial)) (2*p.factorial) (inputBits n p) z.1.natAbs
  (y.1,y.2.1,z.2+y.2.2)

theorem measuredCopies_spec (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r)
    (hn : ∀ x, x ∉ N x) (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (p : ℕ) (hp : 3 ≤ p) :
    let t := measuredCopies σ A α o N p
    t.1 = (edgeSets (fun x => (N x).toFinset) p).card ∧ t.2.1 = 0 ∧
    t.2.2 ≤ injectionBudget σ A α o N r 1 p + inputBits n p*(Nat.clog 2 (2*p.factorial)+1) := by
  have h : small 1 (fun _ : Fin n => 1) := by simp [small]
  obtain ⟨he,hc⟩ := measuredInject_spec σ A α o N hr hr' hn 1 _ _
    (fun _ : Fin p => fun _ => 1) le_rfl h h (fun _ => h)
  have hd := Sieve.finish_spec o N hn hs 0 p hp
  simp only [Sieve.finish,Sieve.numerator,Fintype.card_fin] at hd
  simp only [measuredCopies,he,hd]
  exact ⟨trivial,trivial,Nat.add_le_add_right hc _⟩

end DyadicRank.Cache.Slots
