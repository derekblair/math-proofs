import URMCodeFibers

namespace URMForestLift.Reduction
open Summary Summary.Bits Finset

namespace Summary.Bits

/-- Count distinct live values in the emitted row, skipping inactive
padding and identifying all copies of a value. -/
def pinCount {b n m : ℕ} (s : Row b n m) :=
  (univ.image (s.2.2.2.2 ∘ token s.1)).card

theorem indexed_count {T I : Type} [Fintype T] [Fintype I] (r : T → ℕ) (f : I → T) :
    (univ.image (indexRank r ∘ f)).card = (univ.image (r ∘ f)).card := by
  -- Count below a value on all of T. This map need only be injective
  -- on the values actually reached by f, which can repeat or skip tokens.
  let below : ℕ → Fin (Fintype.card T + 1) := fun x =>
    ⟨(univ.filter fun j => r j < x).card,Nat.lt_succ_of_le (card_le_univ _)⟩
  symm
  refine Finset.card_bij (fun x _ => below x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨i,hi,rfl⟩
  · intro x hx y hy h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    change indexRank r (f i) = indexRank r (f j) at h
    exact le_antisymm ((indexRank_le r (f i) (f j)).mp (le_of_eq h))
      ((indexRank_le r (f j) (f i)).mp (le_of_eq h.symm))
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact ⟨r (f i),mem_image.mpr ⟨i,hi,rfl⟩,rfl⟩

end Summary.Bits

namespace Output
variable {E V : Type} [LinearOrder E] [LinearOrder V]

theorem row_count (B b : Finset V) (t : Tree E V) (hb : b ⊆ B) (d : V → Bool)
    (u : V → ℕ) (w : E → ℕ ×ₗ Bool) :
    pinCount (row B b t d u w) = (values b t.edges u w).card := by
  let f : Pins (mask B b) (Fin t.edges.card) → Token B.card t.edges.card := token (mask B b)
  exact (indexed_count (ranks B t u w) f).trans (congrArg Finset.card (pin_values B b t hb u w))

def Loss {k : ℕ} (z : Entry k) (n : ℕ) :=
  pinCount z.2.2.1 ≤ n ∧ z.2.2.2 = (-1 : ℤ)^(n - pinCount z.2.2.1)

theorem resize_loss {k j : ℕ} (h : k = j) (z : Entry k) (n : ℕ) :
    Loss (resize h z) n ↔ Loss z n := by
  subst j
  rfl

/-- At a join every input occurrence is exposed and all terminals
remain. Contraction can only remove values from this union. -/
theorem entry_loss [Fintype E] (B b : Finset V) (hb : b ⊆ B) (d : V → Bool)
    (u : V → ℕ) (w : E → ℕ ×ₗ Bool) {g : Tree E V} (c : Compression w b g) :
    Loss (entry B b b univ d u w c) (values b univ u w).card := by
  have sub : values b c.tree.edges u w ⊆ values b univ u w :=
    union_subset_union (Finset.Subset.refl _) (image_subset_image (subset_univ _))
  change pinCount (row B b c.tree d u w) ≤ _ ∧
    URMSignedRank.charge (values b univ u w) (values b c.tree.edges u w) =
      (-1 : ℤ)^((values b univ u w).card - pinCount (row B b c.tree d u w))
  rw [row_count B b c.tree hb d u w,URMSignedRank.charge,card_sdiff_of_subset sub]
  exact ⟨card_le_card sub,rfl⟩

end Output

namespace Summary.Bits.RowJoin
variable {b n k m j : ℕ} (s : Row b n m) (t : Row b k j) (c : ↥(orders s t))

theorem combine_loss {z} (hz : combine s t c = some z) :
    Output.Loss z (codeChain s t c).length := by
  have len : (codeChain s t c).length =
      (Output.values (terminals n k s.1) univ (rank s t c) (weights s t c)).card := by
    rw [exposed_values s t c]
    simp [codeChain,URMSignedRank.Fiber.numeric]
  rw [len]
  unfold combine branch Output.emit at hz
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hz
  apply (Output.resize_loss (bag_card b n k) y _).mpr
  obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp hy
  exact Output.entry_loss (bag b n k) (terminals n k s.1) (filter_subset _ _)
    (onBag false (unionCover (decode s) (decode t))) (rank s t c) (weights s t c) p

end Summary.Bits.RowJoin
end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.Summary.Bits.indexed_count
#print axioms URMForestLift.Reduction.Output.row_count
#print axioms URMForestLift.Reduction.Output.resize_loss
#print axioms URMForestLift.Reduction.Output.entry_loss
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.combine_loss
