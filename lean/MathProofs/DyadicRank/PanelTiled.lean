import MathProofs.DyadicRank.PanelMeasured
import MathProofs.DyadicRank.MomentQuery

/-! Run the three-regime traversal on the same opened tree and prime
stream as the schoolbook reference, including exact copy division. -/
noncomputable section
namespace DyadicRank.Cache.Slots
open Arena Route Sparse Hier Sieve
variable {n r p : ℕ}

def tiledPaths (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (diag : Bool) (M : ℕ) (ks : List (Weights (Fin n))) (u z : Weight (Fin n)) :=
  let m := internal ks
  runOpened σ A α o N M m fun q h t =>
    letI : Fact q.Prime := ⟨h⟩
    MomentGrid.pathsAt (WordSieve.bits n M m) M α o t diag ks u z

theorem tiledPaths_spec (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (diag : Bool) (M : ℕ) (ks : List (Weights (Fin n))) (u z : Weight (Fin n))
    (hu : small M u) (hz : small M z) (hk : ∀ ws ∈ ks, ∀ f ∈ ws, small M f) :
    let m := internal ks
    let t := tiledPaths σ A α o N diag M ks u z
    t.1 = masked diag N ks u z ∧
    t.2 ≤ measuredBudget σ A α o N r M m
      (MomentGrid.pathsBound n (depth o) (WordSieve.bits n M m) M α r m ks.length) := by
  have hb := masked_bound diag N ks u z M hu hz hk
  rw [Fintype.card_fin] at hb
  dsimp only [tiledPaths]
  apply runOpened_spec σ A α o N hr hp M (internal ks) _ (masked diag N ks u z) _ hb
  intro q h hq t ht he
  letI : Fact q.Prime := ⟨h⟩
  exact MomentGrid.pathsAt_spec (o := o) _ M α hq t ht hp he diag ks u z hu hz hk

def tiledInject (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M : ℕ) (u z : Weight (Fin n)) (w : Fin p → Weight (Fin n)) :=
  runOpened σ A α o N M p fun q h t =>
    letI : Fact q.Prime := ⟨h⟩
    MomentGrid.injectAt (WordSieve.bits n M p) M α o t u z w

def tiledBudget (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (r M p : ℕ) :=
  measuredBudget σ A α o N r M p
    (MomentGrid.injectBound n (depth o) (WordSieve.bits n M p) M α r p)

theorem tiledInject_spec (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (hn : ∀ x, x ∉ N x) (M : ℕ) (u z : Weight (Fin n)) (w : Fin p → Weight (Fin n))
    (hm : 1 ≤ M) (hu : small M u) (hz : small M z) (hw : ∀ i, small M (w i)) :
    let t := tiledInject σ A α o N M u z w
    t.1 = labeled o N 0 M u z w ∧ t.2 ≤ tiledBudget σ A α o N r M p := by
  have hb := WordSieve.radius o N hn M u z w hm hu hz hw
  rw [Fintype.card_fin] at hb
  dsimp only [tiledInject,tiledBudget]
  rw [← WordSieve.target_eq o N 0 M u z w hm hu hz hw]
  apply runOpened_spec σ A α o N hr hp M p _ _ _ hb
  intro q h hq t ht he
  letI : Fact q.Prime := ⟨h⟩
  exact MomentGrid.injectAt_spec (o := o) _ M α hq t ht hp he u z w hu hz hw

def tiledCopies (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n) (p : ℕ) :=
  let z := tiledInject σ A α o N 1 (fun _ => 1) (fun _ => 1) (fun _ : Fin p => fun _ => 1)
  let y := Bits.divide (Nat.clog 2 (2*p.factorial)) (2*p.factorial) (inputBits n p) z.1.natAbs
  (y.1,y.2.1,z.2+y.2.2)

theorem tiledCopies_spec (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r)
    (hn : ∀ x, x ∉ N x) (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (p : ℕ) (hp : 3 ≤ p) :
    let t := tiledCopies σ A α o N p
    t.1 = (edgeSets (fun x => (N x).toFinset) p).card ∧ t.2.1 = 0 ∧
    t.2.2 ≤ tiledBudget σ A α o N r 1 p + inputBits n p*(Nat.clog 2 (2*p.factorial)+1) := by
  have h : small 1 (fun _ : Fin n => 1) := by simp [small]
  obtain ⟨he,hc⟩ := tiledInject_spec σ A α o N hr hr' hn 1 _ _
    (fun _ : Fin p => fun _ => 1) le_rfl h h (fun _ => h)
  have hd := Sieve.finish_spec o N hn hs 0 p hp
  simp only [Sieve.finish,Sieve.numerator,Fintype.card_fin] at hd
  simp only [tiledCopies,he,hd]
  exact ⟨trivial,trivial,Nat.add_le_add_right hc _⟩

end DyadicRank.Cache.Slots
