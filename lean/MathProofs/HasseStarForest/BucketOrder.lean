import MathProofs.HasseStarForest.AnchorPartition

namespace HasseStarForest.BucketOrder
open AnchorPartition OracleResidue
noncomputable section
open scoped Classical

variable {X : Type} [Fintype X] {m : ℕ} (b : X → Fin m) (r : X → X → Prop)

abbrev Block (i : Fin m) := {x // b x = i}

def inc (i : Fin m) : Block b i ↪ X := ⟨Subtype.val, Subtype.val_injective⟩

def Sorted (f : Label X) := ∀ x y, b x < b y → f x < f y

abbrev LocalOrders := ∀ i, LinearExtensions (Block b i) (fun x y => r x.val y.val)

abbrev Global := {f : Label X // Sorted b f ∧ ∀ x y, r x y → f x ≤ f y}

def restrict (f : Global b r) : LocalOrders b r :=
  fun i => ⟨compress (inc b i) f.val, fun x y h =>
    (compress_le _ _ _ _).mpr (f.property.2 _ _ h)⟩

theorem unique_order (f g : Label X) (h : ∀ x y, f x ≤ f y → g x ≤ g y) : g = f := by
  have hm : Monotone (f.symm.trans g) := by
    intro i j hij
    exact h _ _ (by simpa using hij)
  ext x : 1
  simpa using StanleyIdentity.eq_id_of_monotone _ hm (f x)

theorem restrict_injective : Function.Injective (restrict b r) := by
  intro f g he
  apply Subtype.ext
  apply unique_order
  intro x y h
  rcases lt_trichotomy (b x) (b y) with hl | eq | hg
  · exact (f.property.1 _ _ hl).le
  · let u : Block b (b y) := ⟨x, eq⟩
    let v : Block b (b y) := ⟨y, rfl⟩
    have hh : (restrict b r g (b y)).val u ≤ (restrict b r g (b y)).val v :=
      (compress_le (inc b (b y)) g.val u v).mpr h
    rw [← he] at hh
    exact (compress_le (inc b (b y)) f.val u v).mp hh
  · exact (not_lt_of_ge h (g.property.1 _ _ hg)).elim

def key (t : LocalOrders b r) (x : X) : Fin m ×ₗ ℕ :=
  toLex (b x, ((t (b x)).val ⟨x, rfl⟩).val)

theorem key_block (t : LocalOrders b r) (i : Fin m) (x : Block b i) :
    key b r t x.val = toLex (i, ((t i).val x).val) := by
  rcases x with ⟨x, rfl⟩
  rfl

theorem key_injective (t : LocalOrders b r) : Function.Injective (key b r t) := by
  intro x y h
  have e : b x = b y := congrArg (fun z : Fin m ×ₗ ℕ => (ofLex z).1) h
  let u : Block b (b y) := ⟨x, e⟩
  let v : Block b (b y) := ⟨y, rfl⟩
  change key b r t u.val = key b r t v.val at h
  rw [key_block, key_block] at h
  exact congrArg Subtype.val ((t (b y)).val.injective
    (Fin.ext (congrArg (fun z : Fin m ×ₗ ℕ => (ofLex z).2) h)))

theorem restrict_surjective (hr : ∀ x y, r x y → b x ≤ b y) :
    Function.Surjective (restrict b r) := by
  intro t
  letI := LinearOrder.lift' (key b r t) (key_injective b r t)
  let f : Label X := (Fintype.orderIsoFinOfCardEq (α := X) rfl).symm.toEquiv
  have cmp (x y : X) : f x ≤ f y ↔ key b r t x ≤ key b r t y :=
    (Fintype.orderIsoFinOfCardEq (α := X) rfl).symm.le_iff_le
  have local_le (i : Fin m) (u v : Block b i) (h : (t i).val u ≤ (t i).val v) :
      f u.val ≤ f v.val := by
    rw [cmp, key_block, key_block]
    exact Prod.Lex.toLex_le_toLex.mpr (.inr ⟨rfl, Fin.le_def.mp h⟩)
  have hs : Sorted b f := by
    intro x y h
    apply lt_of_not_ge
    rw [cmp]
    exact not_le_of_gt (Prod.Lex.toLex_lt_toLex.mpr (.inl h))
  have hf (x y : X) (h : r x y) : f x ≤ f y := by
    rcases (hr x y h).eq_or_lt with e | l
    · exact local_le (b y) ⟨x, e⟩ ⟨y, rfl⟩ ((t _).property _ _ h)
    · exact (hs _ _ l).le
  refine ⟨⟨f, hs, hf⟩, ?_⟩
  funext i
  apply Subtype.ext
  exact (compress_eq (inc b i) f (t i).val).mpr (local_le i)

theorem count (hr : ∀ x y, r x y → b x ≤ b y) :
    Nat.card (Global b r) = ∏ i, Nat.card
      (LinearExtensions (Block b i) (fun x y => r x.val y.val)) := by
  rw [Nat.card_congr (Equiv.ofBijective _ ⟨restrict_injective b r, restrict_surjective b r hr⟩)]
  simp only [LocalOrders, Nat.card_eq_fintype_card, Fintype.card_pi]

end
end HasseStarForest.BucketOrder
