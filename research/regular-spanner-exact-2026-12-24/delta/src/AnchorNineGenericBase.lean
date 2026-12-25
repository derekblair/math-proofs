import AnchorNineSplitBase
open Finset GraphClassRows WindowStructure
namespace ShapeReduction
def anchor9GenericSubBatch (a b r k : ℕ) (W : Finset (Fin 9 × Fin 9)) : Prop :=
  ∀ V : (anchor9Right.powersetCard (k-W.card)), ¬localTwoFactorConditions (anchorA a b r (W ∪ V.val))
instance (a b r k : ℕ) (W : Finset (Fin 9 × Fin 9)) : Decidable (anchor9GenericSubBatch a b r k W) := by unfold anchor9GenericSubBatch; infer_instance
theorem anchor9GenericPartitionAssemble (a b r k : ℕ)
    (h : ∀ W : anchor9Left.powerset, W.val.card ≤ k → anchor9GenericSubBatch a b r k W.val) :
    ∀ E : ((anchorRestEdges 9).powersetCard k), ¬localTwoFactorConditions (anchorA a b r E.val) := by
  intro E
  have hE : E.val ∈ (anchorRestEdges 9).powersetCard k := E.property
  have hsub := (mem_powersetCard.mp hE).1
  have hcard := (mem_powersetCard.mp hE).2
  let W := E.val ∩ anchor9Left
  let V := E.val \ anchor9Left
  have hw : W ∈ anchor9Left.powerset := mem_powerset.mpr inter_subset_right
  have hc := card_sdiff_add_card_inter E.val anchor9Left
  change V.card + W.card = E.val.card at hc
  have hwcard : W.card ≤ k := by omega
  have hvsub : V ⊆ anchor9Right := by
    intro x hx
    exact mem_sdiff.mpr ⟨hsub (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  have hv : V ∈ anchor9Right.powersetCard (k-W.card) :=
    mem_powersetCard.mpr ⟨hvsub, by omega⟩
  have he : E.val = W ∪ V := by
    ext x
    by_cases hx : x ∈ anchor9Left <;> simp [W,V,hx]
  have hn := h ⟨W,hw⟩ hwcard ⟨V,hv⟩
  rw [he]
  exact hn
#print axioms anchor9GenericPartitionAssemble
end ShapeReduction
