import MathProofs.ATSPCore.Masks

/-! The shape guard on generated cuts is a single comparison before
the three nested enumerations. Every skipped layer contributes none. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

variable [Fintype V] {S : Finset V} {P : Parts V} {d s : ℕ}

theorem shape_iff (mem : P ∈ cutsOf S d s) (hd : d ≤ (univ \ S).card)
    (hs : d+s ≤ (L+1)*(univ \ S).card) :
    P.Shape S L ↔ 2*d+s ≤ S.card := by
  have suff := (cut_sizes mem).1
  obtain ⟨A,ha,h⟩ := mem_biUnion.mp mem
  obtain ⟨E,he,h⟩ := mem_biUnion.mp h
  obtain ⟨T,ht,rfl⟩ := mem_image.mp h
  obtain ⟨asub,_⟩ := mem_powersetCard.mp ha
  obtain ⟨esub,ec⟩ := mem_powersetCard.mp he
  obtain ⟨tsub,tc⟩ := mem_powersetCard.mp ht
  have col : (S \ A) ∪ E ⊆ S := union_subset sdiff_subset (esub.trans asub)
  have sep (x) (hx : x ∈ T) := (mem_sdiff.mp (tsub hx)).2
  let Z : Parts V := ⟨(S \ A) ∪ T,(S \ A) ∪ E⟩
  have exits : Z.exits = E := by
    ext x
    simp only [Z,Parts.exits,mem_sdiff,mem_union]
    have f : x ∈ E → x ∈ A := fun h => esub h
    have g : x ∈ E → x ∈ S := fun h => asub (esub h)
    have r := sep x
    tauto
  have sinks : Z.sinks = T := by
    ext x
    simp only [Z,Parts.sinks,mem_sdiff,mem_union]
    have g : x ∈ E → x ∈ S := fun h => asub (esub h)
    have r := sep x
    tauto
  change Z.Shape S L ↔ _
  change (Z.suffix S).card = s at suff
  constructor
  · intro sh
    simpa only [exits,ec,suff] using sh.room
  intro room
  refine ⟨col,?_,by rw [exits,sinks,ec,tc],by rwa [exits,ec],by rwa [exits,ec,suff],
    by rwa [exits,ec,suff]⟩
  intro x hx hS
  exact mem_union_left _ ((mem_union.mp hx).resolve_right fun h => sep x h hS)

theorem skipped [Fintype I] (N : Network V I) (hd : d ≤ (univ \ S).card)
    (hs : d+s ≤ (L+1)*(univ \ S).card) (bad : ¬ 2*d+s ≤ S.card) (k : ℕ) :
    Stream.visit S d s (fun P => Stream.price N S P L k) = none := by
  rw [Stream.visit_eq]
  apply Stream.ext_cost
  intro z
  rw [Word.le_best]
  refine iff_of_false ?_ (by simp [Word.Le])
  rintro ⟨P,hp,h⟩
  have no := mt (shape_iff hp hd hs).mp bad
  simp [Stream.price,no,Word.Le] at h

end ATSPCore.Meter
