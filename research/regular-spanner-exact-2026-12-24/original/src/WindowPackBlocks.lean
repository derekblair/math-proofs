import WindowMultiCompletion
open Finset Classical
namespace ShapeReduction
theorem pack_finset_blocks {W I:Type*} [DecidableEq W] [DecidableEq I]
 (s:Finset I) (a:I→ℕ) (U:Finset W) (hs:∑ i∈s,a i≤U.card):
 ∃ R:I→Finset W,(∀ i∈s,R i⊆U∧(R i).card=a i)∧
 (∀ i∈s,∀ j∈s,i≠j→Disjoint (R i) (R j)) := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty => exact ⟨fun _=>∅,by simp,by simp⟩
  | @insert i s hi ih=>
    rw [sum_insert hi] at hs
    obtain ⟨P,hPU,hPc⟩:=exists_subset_card_eq (show a i≤U.card from by omega)
    have hsub:(U\P).card=U.card-a i:=by rw [card_sdiff_of_subset hPU,hPc]
    obtain ⟨R,hR,hD⟩:=ih (U\P) (by omega)
    let Q:=fun j=>if j=i then P else R j
    refine ⟨Q,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with he|hj
      · subst j
        simpa [Q] using And.intro hPU hPc
      · have hne:j≠i:=fun he=>hi (he ▸ hj)
        have h:=hR j hj
        exact ⟨by simpa [Q,hne] using h.1.trans sdiff_subset,by simpa [Q,hne] using h.2⟩
    · intro j hj k hk hjk
      rcases mem_insert.mp hj with he|hj
      · subst j
        have hk':k∈s:=(mem_insert.mp hk).resolve_left (Ne.symm hjk)
        have hd:Disjoint P (R k):=by
          apply disjoint_left.mpr
          intro x hx hx'
          exact (mem_sdiff.mp ((hR k hk').1 hx')).2 hx
        simpa [Q,Ne.symm hjk] using hd
      · rcases mem_insert.mp hk with he|hk
        · subst k
          have hd:Disjoint P (R j):=by
            apply disjoint_left.mpr
            intro x hx hx'
            exact (mem_sdiff.mp ((hR j hj).1 hx')).2 hx
          simpa [Q,hjk] using hd.symm
        · have hji:j≠i:=fun he=>hi (he ▸ hj)
          have hki:k≠i:=fun he=>hi (he ▸ hk)
          simpa [Q,hji,hki] using hD j hj k hk hjk
#print axioms pack_finset_blocks
end ShapeReduction
