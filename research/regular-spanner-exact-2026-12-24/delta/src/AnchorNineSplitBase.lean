import AnchorEight
open Finset GraphClassRows WindowStructure
namespace ShapeReduction
def anchor9Left : Finset (Fin 9 × Fin 9) := {(3,4),(3,5),(3,6),(3,7),(3,8)}
def anchor9Right : Finset (Fin 9 × Fin 9) := anchorRestEdges 9 \ anchor9Left
def anchor9SubBatch (W : Finset (Fin 9 × Fin 9)) : Prop :=
  ∀ V : (anchor9Right.powersetCard (4-W.card)), ¬localTwoFactorConditions (anchorA 2 3 1 (W ∪ V.val))
instance (W : Finset (Fin 9 × Fin 9)) : Decidable (anchor9SubBatch W) := by unfold anchor9SubBatch; infer_instance
theorem anchor9PartitionAssemble
    (h : ∀ W : anchor9Left.powerset, W.val.card ≤ 4 → anchor9SubBatch W.val) :
    ∀ E : ((anchorRestEdges 9).powersetCard 4), ¬localTwoFactorConditions (anchorA 2 3 1 E.val) := by
  intro E
  have hE : E.val ∈ (anchorRestEdges 9).powersetCard 4 := E.property
  have hsub := (mem_powersetCard.mp hE).1
  have hcard := (mem_powersetCard.mp hE).2
  let W := E.val ∩ anchor9Left
  let V := E.val \ anchor9Left
  have hw : W ∈ anchor9Left.powerset := mem_powerset.mpr inter_subset_right
  have hc := card_sdiff_add_card_inter E.val anchor9Left
  change V.card + W.card = E.val.card at hc
  have hwcard : W.card ≤ 4 := by omega
  have hvsub : V ⊆ anchor9Right := by
    intro x hx
    exact mem_sdiff.mpr ⟨hsub (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  have hv : V ∈ anchor9Right.powersetCard (4-W.card) :=
    mem_powersetCard.mpr ⟨hvsub, by omega⟩
  have he : E.val = W ∪ V := by
    ext x
    by_cases hx : x ∈ anchor9Left <;> simp [W,V,hx]
  have hn := h ⟨W,hw⟩ hwcard ⟨V,hv⟩
  rw [he]
  exact hn
#print axioms anchor9PartitionAssemble
end ShapeReduction
