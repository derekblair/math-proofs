import MathProofs.DyadicRank.CropRam

/-! Linearize triples in the same order as the three nested batches.
All triples share the final two gather slots and the crop scratch.
An input can be a view into the array below the result slots. -/
noncomputable section
namespace DyadicRank.Shared.Ram
open SevenWords (words)
open BufferStack
open TileGrid (count)
variable {I D J : Type} [Fintype I] [Fintype D] [Fintype J] {q d : ℕ}

def jobs (x k y d : ℕ) := count x d * count k d * count y d

abbrev Jobs (I D J : Type) [Fintype I] [Fintype D] [Fintype J] (d : ℕ) :=
  Fin (jobs (Fintype.card I) (Fintype.card D) (Fintype.card J) d)

def number (I D J : Type) [Fintype I] [Fintype D] [Fintype J] (d : ℕ) :
    (Blocks I d × Blocks D d) × Blocks J d ≃ Jobs I D J d :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

def tileTop (z d n : ℕ) := slot d z (n+2) + peak (cropPlan d)
def tileFee (B t d : ℕ) := d^2*(2*(B+1)+7*t)

theorem grid_charge (B t d x k y : ℕ) :
    jobs x k y d * (cropCost B t d + tileFee B t d) = gridCost B t d x k y := by
  unfold jobs cropCost squareCost tileFee gridCost MomentGrid.columns MomentGrid.gridMoves
  ring

abbrev Input (I J : Type) (q : ℕ) := Mem → I → J → ZMod q

def Ready {U V : Type} (z : ℕ) (A : Input U V q) : Prop :=
  ∀ ⦃a b : Mem⦄ ⦃h : ℕ⦄, Change z h a b → A b = A a

def tileLeft (J : Type) [Fintype J] (hd : 0 < d) (A : Input I D q)
    (i : Jobs I D J d) : View d :=
  let u := (number I D J d).symm i
  fun a => words (MomentGrid.piece hd (A a) u.1.1 u.1.2)

def tileRight (I : Type) [Fintype I] (hd : 0 < d) (C : Input D J q)
    (i : Jobs I D J d) : View d :=
  let u := (number I D J d).symm i
  fun a => words (MomentGrid.piece hd (C a) u.1.2 u.2)

def grid (K : Driver) (B t z : ℕ) (hd : 0 < d) (A : Input I D q) (C : Input D J q)
    (a : Mem) :=
  loop (K d) (tileFee B t d) z (tileLeft J hd A) (tileRight I hd C) a
    (jobs (Fintype.card I) (Fintype.card D) (Fintype.card J) d)

def readTiles (I D J : Type) [Fintype I] [Fintype D] [Fintype J] (d z : ℕ) (b : Mem)
    (x : Blocks I d) (k : Blocks D d) (y : Blocks J d) :=
  load d (slot d z (number I D J d ((x,k),y)).val) b

theorem grid_spec (S B t z : ℕ) (hd : 0 < d) (A : Input I D q) (C : Input D J q)
    (a : Mem) (ha : Ready z A) (hc : Ready z C)
    (hs : tileTop z d (jobs (Fintype.card I) (Fintype.card D) (Fintype.card J) d) ≤ a.size) :
    let b := grid (driver S B q t) B t z hd A C a
    Change z (tileTop z d (jobs (Fintype.card I) (Fintype.card D) (Fintype.card J) d)) a b.1 ∧
      (readTiles I D J d z b.1,b.2) = tiles (prepare S B q t) B t hd (A a) (C a) := by
  have hx : ∀ i, Below z (tileLeft J hd A i) := by
    intro i u v h e
    dsimp only [tileLeft]
    rw [ha e]
  have hy : ∀ i, Below z (tileRight I hd C i) := by
    intro i u v h e
    dsimp only [tileRight]
    rw [hc e]
  obtain ⟨e,r,w⟩ := loop_spec (driver_spec S B q t d) (tileFee B t d) z
    (tileLeft J hd A) (tileRight I hd C) a hx hy hs _ le_rfl
  rw [tiles_eq]
  refine ⟨e,Prod.ext ?_ (w.trans (grid_charge B t d _ _ _))⟩
  funext x k y
  let i := number I D J d ((x,k),y)
  have hi := r i i.isLt
  simp only [i,tileLeft,tileRight,Equiv.symm_apply_apply] at hi
  exact hi

theorem tiles_stable {a b : Mem} {out end_ z : ℕ} (e : Change out end_ a b) (hz : end_ ≤ z) :
    readTiles I D J d z b = readTiles I D J d z a := by
  funext x k y
  exact load_eq e (Or.inr (hz.trans (slot_ge _ _ _)))

/-- For the actual projection shape the last address of this phase fits
the earlier frame. With no winners there are no products to dispatch. -/
theorem grid_fits (base x s : ℕ) (hs : 0 < s) (hx : s ≤ x) :
    let z := base + 2*x*s + (2^Nat.clog 2 s)^2
    tileTop z s (triples x s) ≤ base + peak (projectionPlan x s) := by
  have ht : 0 < triples x s := by
    have hu := (Cache.Slots.Deferred.Direct.tilesCover x s hs hx).1
    have hv := (Cache.Slots.Deferred.Direct.tilesCover s s hs le_rfl).1
    exact Nat.mul_pos (Nat.mul_pos hu hv) hv
  have hp : peak (cropPlan s) ≤ peak (BufferStack.copies (cropPlan s) (triples x s)) := by
    cases h : triples x s with
    | zero => omega
    | succ k => exact le_max_left _ (peak (BufferStack.copies (cropPlan s) k))
  dsimp only [projectionPlan,tileTop,slot]
  rw [peak,peak,add_mul (triples x s)]
  omega

end DyadicRank.Shared.Ram
