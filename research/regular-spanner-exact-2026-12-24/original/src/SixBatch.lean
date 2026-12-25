import CubicLower
open Finset GraphClassRows WindowStructure
namespace ShapeReduction
def left6 : Finset (Fin 6×Fin 6) := {(0,1),(0,2),(0,3),(0,4),(0,5)}
def right6 : Finset (Fin 6×Fin 6) := {(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)}
def sixBatch (W:Finset (Fin 6×Fin 6)) : Prop :=
  ∀ V∈right6.powersetCard 6, reg6Q (W∪V) → ∀ A∈(W∪V).powersetCard 6, ¬covers6 A (W∪V)
instance (W:Finset (Fin 6×Fin 6)) : Decidable (sixBatch W) := by unfold sixBatch; infer_instance
theorem six_split_upper : upper6=left6∪right6 := by decide
theorem six_left_character (p:Fin 6×Fin 6) : p∈left6↔p.1=0∧p.2≠0 := by
  revert p
  decide
open Classical in
theorem six_split_Q (Q:Finset (Fin 6×Fin 6)) (h:Q∈allReg6) :
    ∃ W∈left6.powersetCard 3, ∃ V∈right6.powersetCard 6, Q=W∪V := by
  have hreg:reg6Q Q:=(mem_filter.mp h).2
  have hQsub:Q⊆upper6:=(mem_powersetCard.mp (mem_filter.mp h).1).1
  have hQcard:Q.card=9:=(mem_powersetCard.mp (mem_filter.mp h).1).2
  let W:=Q∩left6
  let V:=Q\left6
  have hWcard:W.card=3:=by
    have he : (univ.filter (fun y:Fin 6=>edgeLabel 0 y∈Q)).card=W.card:=by
      apply card_bij (fun y _=>edgeLabel 0 y)
      · intro y hy
        have hQy:edgeLabel 0 y∈Q:=(mem_filter.mp hy).2
        have hUy:=hQsub hQy
        have hne:y≠0:=by
          intro hz
          subst y
          simp [upper6,edgeLabel] at hUy
        have hlabel:edgeLabel (0:Fin 6) y=(0,y):=by simp [edgeLabel]
        exact mem_inter.mpr ⟨hQy,(six_left_character _).mpr (by rw [hlabel]; exact ⟨rfl,hne⟩)⟩
      · intro x _ y _ hh
        simpa [edgeLabel] using congrArg Prod.snd hh
      · intro p hp
        have hpQ: p∈Q:=(mem_inter.mp hp).1
        have hpL:= (six_left_character _).mp (mem_inter.mp hp).2
        have hpEq:edgeLabel (0:Fin 6) p.2=p:=by
          apply Prod.ext
          · simpa [edgeLabel] using hpL.1.symm
          · simp [edgeLabel]
        exact ⟨p.2,mem_filter.mpr ⟨mem_univ _,hpEq ▸ hpQ⟩,hpEq⟩
    exact he.symm.trans (hreg 0)
  have hVsub:V⊆right6:=by
    intro p hp
    have hpQ:=hQsub (mem_sdiff.mp hp).1
    rw [six_split_upper] at hpQ
    exact (mem_union.mp hpQ).resolve_left (mem_sdiff.mp hp).2
  have hVcard:V.card=6:=by
    have hcard:=card_sdiff_add_card_inter Q left6
    change V.card+W.card=Q.card at hcard
    omega
  have hEq:Q=W∪V:=by
    ext p
    by_cases hp:p∈left6 <;> simp [W,V,hp]
  exact ⟨W,mem_powersetCard.mpr ⟨inter_subset_right,hWcard⟩,V,mem_powersetCard.mpr ⟨hVsub,hVcard⟩,hEq⟩
theorem six_assemble_batches (h:∀ W∈left6.powersetCard 3,sixBatch W) :
    ∀ Q∈allReg6,∀ A∈Q.powersetCard 6,¬covers6 A Q := by
  intro Q hQ
  have hr:reg6Q Q:=(mem_filter.mp hQ).2
  obtain ⟨W,hW,V,hV,rfl⟩:=six_split_Q Q hQ
  exact h W hW V hV hr
#print axioms six_assemble_batches
end ShapeReduction
