import MathProofs.HasseStarForest.BucketOrder
import MathProofs.HasseStarForest.WindowOracle

namespace HasseStarForest.BlockShuffle
open AnchorPartition BucketOrder OracleResidue WindowOracle
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {m : ℕ} (b : X → Fin m)

abbrev Ranks := ∀ i, Label (Block b i)

def ranks (f : Label X) : Ranks b := fun i => compress (inc b i) f

/-- Rearrange each block within its occupied positions, leaving the interleaving fixed. -/
def put (f : Label X) (t : Ranks b) : Label X :=
  let e := Equiv.sigmaFiberEquiv b
  e.symm.trans ((Equiv.sigmaCongrRight fun i =>
    (t i).trans (ranks b f i).symm).trans (e.trans f))

theorem put_apply (f : Label X) (t : Ranks b) (i) (x : Block b i) :
    put b f t x.val = f (((ranks b f i).symm (t i x)).val) := by
  rcases x with ⟨x, rfl⟩
  rfl

theorem put_block (f : Label X) (t : Ranks b) (x : X) :
    ∃ y, b y = b x ∧ put b f t x = f y :=
  ⟨_, ((ranks b f (b x)).symm (t (b x) ⟨x,rfl⟩)).property, rfl⟩

theorem ranks_put (f : Label X) (t : Ranks b) : ranks b (put b f t) = t := by
  funext i
  apply (compress_eq _ _ _).mpr
  intro x y h
  change put b f t x.val ≤ put b f t y.val
  rw [put_apply, put_apply]
  apply (compress_le (inc b i) f _ _).mp
  change ranks b f i _ ≤ ranks b f i _
  simpa using h

theorem restore (f : Label X) (t : Ranks b) :
    put b (put b f t) (ranks b f) = f := by
  ext x : 1
  let u : Block b (b x) := ⟨x,rfl⟩
  change put b (put b f t) (ranks b f) u.val = f u.val
  rw [put_apply, ranks_put, put_apply]
  simp

variable [PartialOrder X] (r : X → X → Prop)

/-- The base order has uniform strict comparisons across blocks. -/
def Uniform : Prop := ∀ x y u v : X, x < y → b u = b x → b v = b y → u < v

theorem base (hu : Uniform b) (f : Label X) (t : Ranks b) (hf : Monotone f) :
    Monotone (put b f t) := by
  intro x y h
  rcases h.eq_or_lt with e | l
  · exact e ▸ le_rfl
  obtain ⟨u, hu', eu⟩ := put_block b f t x
  obtain ⟨v, hv', ev⟩ := put_block b f t y
  rw [eu, ev]
  exact hf (hu x y u v l hu' hv').le

def combined (x y : X) := x ≤ y ∨ (b x = b y ∧ r x y)

def extract (f : LinearExtensions X (combined b r)) : LocalOrders b r :=
  fun i => ⟨ranks b f.val i, fun x y h => (compress_le _ _ _ _).mpr
    (f.property _ _ (.inr ⟨x.property.trans y.property.symm,h⟩))⟩

def shuffle (hu : Uniform b) :
    LinearExtensions X (· ≤ ·) × LocalOrders b r ≃
      LinearExtensions X (combined b r) × Ranks b where
  toFun z := (⟨put b z.1.val (fun i => (z.2 i).val), by
    intro x y h
    rcases h with h | ⟨e,h⟩
    · exact base b hu _ _ (fun {_ _} => z.1.property _ _) h
    let u : Block b (b y) := ⟨x,e⟩
    let v : Block b (b y) := ⟨y,rfl⟩
    apply (compress_le (inc b (b y)) _ u v).mp
    change ranks b (put b z.1.val _) (b y) u ≤ ranks b (put b z.1.val _) (b y) v
    rw [ranks_put]
    exact (z.2 _).property u v h⟩, ranks b z.1.val)
  invFun z := (⟨put b z.1.val z.2, fun _ _ h =>
    base b hu _ _ (fun {_ _} e => z.1.property _ _ (.inl e)) h⟩, extract b r z.1)
  left_inv z := by
    apply Prod.ext
    · exact Subtype.ext (restore b _ _)
    · funext i
      exact Subtype.ext (congrFun (ranks_put b z.1.val (fun j => (z.2 j).val)) i)
  right_inv z := Prod.ext (Subtype.ext (restore b _ _)) (ranks_put b _ _)

/-- Only the base order needs an anchor cover. Internal orders are counted separately. -/
theorem count {A : Type} [Fintype A] (a : A ↪ X) (hu : Uniform b)
    (hc : ∀ x y, x ⋖ y → x ∈ Set.range a ∨ y ∈ Set.range a) :
    Nat.card (LinearExtensions X (combined b r)) * (∏ i, (Fintype.card (Block b i)).factorial) =
      (∑ g : Label A, if valid a g then Nat.card (LinearExtensions (Query a) (rel a g)) else 0) *
      ∏ i, Nat.card (LinearExtensions (Block b i) (fun x y => r x.val y.val)) := by
  rw [← count_oracles a hc]
  have h := (Nat.card_congr (shuffle b r hu)).symm
  rw [Nat.card_prod, Nat.card_prod] at h
  have hr : Nat.card (Ranks b) = ∏ i, (Fintype.card (Block b i)).factorial := by
    unfold Ranks
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    exact Finset.prod_congr rfl fun i _ => Fintype.card_equiv (Fintype.equivFin _)
  rw [hr] at h
  simpa only [LocalOrders, Nat.card_eq_fintype_card, Fintype.card_pi] using h

end
end HasseStarForest.BlockShuffle
