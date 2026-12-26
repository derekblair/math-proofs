import MathProofs.DyadicRank.PanelBuild
import MathProofs.DyadicRank.PanelInject

/-! The archive and exclusion product are built once, before either
screened traversal. The caller supplies the oracle and its counter. -/
noncomputable section
namespace DyadicRank.Cache.Slots
open Arena Route Sparse Hier Sieve
variable {n r p : ℕ}

def pipeline (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M p : ℕ) (make : Image n → Tree (depth o) o.vertices → Radix.Oracle) :=
  let v := restore n (Arena.compile o N)
  let f := buildResident α (word n (Arena.entries N)) o v
  let g := formProduct A (depth o) o.vertices f.1
  let z := Radix.generate σ (max 1 g.1) (Nat.lt_of_succ_le (le_max_left _ _))
    (WordSieve.bits n M p) (WordSieve.wide n M p) (WordSieve.bound n M p) (make v f.1)
  (z.1,f.2+g.2+z.2)

def preparation (A α : ℕ) (o : Order (Fin n)) (N : Input n) (r : ℕ) :=
  let d := depth o
  let W := panelWeight n d o.vertices.length
  archiveBudget n (Arena.entries N) r α +
    (3*d*Fermat.framedRate W + ((4*d+1)*W + A*(10*2^d)) + 2*2^d)

theorem pipeline_spec (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M p : ℕ) (make : Image n → Tree (depth o) o.vertices → Radix.Oracle)
    (z : ℤ) (c : ℕ)
    (hz : let v := restore n (Arena.compile o N)
          let f := boards α o v
          screened σ o M p f (make v f) = (z,c)) :
    (pipeline σ A α o N M p make).1 = z ∧
    (pipeline σ A α o N M p make).2 ≤ preparation A α o N r + c := by
  obtain ⟨he,hc⟩ := buildArchive_spec α o N hr hp
  obtain ⟨hv,hd⟩ := formProduct_spec A α (compiled o N).1.tree
  unfold buildArchive at he hc
  dsimp only at hz
  unfold screened boards at hz
  simp only [pipeline,he,boards,hv,hz]
  exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add hc hd) _⟩

/-- Transfer a per-prime bound without replacing the measured charges
by worst cases in the computation. -/
theorem pipeline_le (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M p : ℕ) (make : Image n → Tree (depth o) o.vertices → Radix.Oracle)
    (z : ℤ) (c : ℕ) (hz : |z| ≤ (WordSieve.bound n M p : ℤ))
    (hu : let v := restore n (Arena.compile o N)
          let f := boards α o v
          ∀ q (h : Nat.Prime q), q.Coprime (divisors (depth o) o.vertices f) →
            Nat.clog 2 q ≤ WordSieve.bits n M p →
            (make v f q h).1 = (z : ZMod q).val ∧ (make v f q h).2 ≤ c) :
    let D := divisors (depth o) o.vertices (boards α o (restore n (Arena.compile o N)))
    let t := pipeline σ A α o N M p make
    t.1 = z ∧ t.2 ≤ preparation A α o N r +
      (Radix.requests (WordSieve.bound n M p)*c + setupColumns σ n D M p) := by
  let v := restore n (Arena.compile o N)
  let f := boards α o v
  let y := screened σ o M p f (make v f)
  obtain ⟨he,hc⟩ := screened_le σ α (compiled o N).1 M p (make v f) z c hz hu
  have hy : y = (z,y.2) := Prod.ext he rfl
  obtain ⟨ht,hb⟩ := pipeline_spec σ A α o N hr hp M p make z y.2 hy
  exact ⟨ht,hb.trans (Nat.add_le_add_left hc _)⟩

def runPaths (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (diag : Bool) (M : ℕ) (ks : List (Weights (Fin n))) (u z : Fin n → ℤ) :=
  pipeline σ A α o N M (ks.map List.length).sum (fun v f => oracle o v f diag ks u z)

theorem runPaths_spec (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (diag : Bool) (M : ℕ) (ks : List (Weights (Fin n))) (u z : Fin n → ℤ)
    (hu : ∀ i, |u i| ≤ (M:ℤ)) (hz : ∀ i, |z i| ≤ (M:ℤ))
    (hk : ∀ ws ∈ ks, ∀ f ∈ ws, ∀ i, |f i| ≤ (M:ℤ)) :
    let D := divisors (depth o) o.vertices (boards α o (restore n (Arena.compile o N)))
    let t := runPaths σ A α o N diag M ks u z
    t.1 = masked diag N ks u z ∧
    t.2 ≤ preparation A α o N r + setupColumns σ n D M (ks.map List.length).sum :=
  pipeline_spec σ A α o N hr hp M _ (fun v f => oracle o v f diag ks u z) _ _
    (panelPaths_spec σ α (compiled o N).1 diag M ks u z hu hz hk)

def runInject (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M : ℕ) (u z : Weight (Fin n)) (w : Fin p → Weight (Fin n)) :=
  pipeline σ A α o N M p (fun v f => injectOracle o v f M u z w)

theorem runInject_spec (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (hn : ∀ x, x ∉ N x) (M : ℕ) (u z : Weight (Fin n)) (w : Fin p → Weight (Fin n))
    (hm : 1 ≤ M) (hu : small M u) (hz : small M z) (hw : ∀ i, small M (w i)) :
    let D := divisors (depth o) o.vertices (boards α o (restore n (Arena.compile o N)))
    let t := runInject σ A α o N M u z w
    t.1 = labeled o N 0 M u z w ∧
    t.2 ≤ preparation A α o N r +
      (Radix.requests (WordSieve.bound n M p)*WordSieve.columns (WordSieve.bits n M p) n M p +
        setupColumns σ n D M p) :=
  pipeline_spec σ A α o N hr hp M p (fun v f => injectOracle o v f M u z w) _ _
    (panelInject_spec σ α (compiled o N).1 hn M u z w hm hu hz hw)

/-- Keep the injection charge when normalizing the unit-weight answer. -/
def runCopies (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n) (p : ℕ) :=
  let z := runInject σ A α o N 1 (fun _ => 1) (fun _ => 1) (fun _ : Fin p => fun _ => 1)
  let y := Bits.divide (Nat.clog 2 (2*p.factorial)) (2*p.factorial) (inputBits n p) z.1.natAbs
  (y.1,y.2.1,z.2+y.2.2)

theorem runCopies_spec (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r)
    (hn : ∀ x, x ∉ N x) (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (p : ℕ) (hp : 3 ≤ p) :
    let D := divisors (depth o) o.vertices (boards α o (restore n (Arena.compile o N)))
    let t := runCopies σ A α o N p
    t.1 = (edgeSets (fun x => (N x).toFinset) p).card ∧ t.2.1 = 0 ∧
    t.2.2 ≤ preparation A α o N r +
      (Radix.requests (WordSieve.bound n 1 p)*WordSieve.columns (WordSieve.bits n 1 p) n 1 p +
        setupColumns σ n D 1 p) + inputBits n p*(Nat.clog 2 (2*p.factorial)+1) := by
  have h : small 1 (fun _ : Fin n => 1) := by simp [small]
  obtain ⟨he,hc⟩ := runInject_spec σ A α o N hr hr' hn 1 _ _
    (fun _ : Fin p => fun _ => 1) le_rfl h h (fun _ => h)
  have hd := Sieve.finish_spec o N hn hs 0 p hp
  simp only [Sieve.finish,Sieve.numerator,Fintype.card_fin] at hd
  simp only [runCopies,he,hd]
  exact ⟨trivial,trivial,Nat.add_le_add_right hc _⟩

end DyadicRank.Cache.Slots
