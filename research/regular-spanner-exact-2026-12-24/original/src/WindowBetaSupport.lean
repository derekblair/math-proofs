import WindowBetaCorr
open Finset Classical
namespace ShapeReduction
theorem betaCorrection_symm {d β s a:ℕ} (L:(Option (Fin β)⊕Fin s)↪Fin d) (N:(Fin a⊕Fin β)↪Fin d)
 (Q:((Fin s⊕Fin β)⊕Fin a)→((Fin s⊕Fin β)⊕Fin a)→Prop)
 (hQ:∀ x y,Q x y↔Q y x):
 ∀ x y,betaCorrection L N Q x y↔betaCorrection L N Q y x:=by
  intro x y
  unfold betaCorrection
  rw [liftRelation_symm _ Q hQ x y,liftRelation_symm _ optionStar (by rintro (x|x) (y|y) <;> simp [optionStar]) x y]
theorem betaCorrection_loopless {d β s a:ℕ} (L:(Option (Fin β)⊕Fin s)↪Fin d) (N:(Fin a⊕Fin β)↪Fin d)
 (Q:((Fin s⊕Fin β)⊕Fin a)→((Fin s⊕Fin β)⊕Fin a)→Prop)
 (hQ:∀ x,¬Q x x):
 ∀ x,¬betaCorrection L N Q x x:=by
  intro x h
  rcases h with h|h
  · exact liftRelation_loopless _ Q hQ x h
  · exact liftRelation_loopless _ optionStar (by rintro (x|x) <;> simp [optionStar]) x h
theorem betaCorrection_nonhub {d β s a:ℕ} (L:(Option (Fin β)⊕Fin s)↪Fin d) (N:(Fin a⊕Fin β)↪Fin d)
 (Q:((Fin s⊕Fin β)⊕Fin a)→((Fin s⊕Fin β)⊕Fin a)→Prop)
 (hL:∀ x,(L x).val≠0) (hN:∀ x,(N x).val≠0):
 ∀ x y,betaCorrection L N Q x y→wingNonhub x∧wingNonhub y:=by
  intro x y h
  rcases h with ⟨u,v,rfl,rfl,h⟩|⟨u,v,rfl,rfl,h⟩
  · rcases u with (u|u)|u <;> rcases v with (v|v)|v <;> exact ⟨by first | exact hL _ | exact hN _,by first | exact hL _ | exact hN _⟩
  · exact ⟨hL _,hL _⟩
theorem betaCorrection_base_disjoint {d β s a:ℕ} (L:(Option (Fin β)⊕Fin s)↪Fin d) (N:(Fin a⊕Fin β)↪Fin d)
 (Q:((Fin s⊕Fin β)⊕Fin a)→((Fin s⊕Fin β)⊕Fin a)→Prop)
 (hQ:∀ x y,Q x y↔Q y x) (hSup:∀ x y,¬Q (.inl (.inl x)) (.inl (.inr y))):
 ∀ x y,betaCorrection L N Q x y→¬blockBase (betaR L) (betaX N) x y:=by
  intro x y h
  rcases h with ⟨u,v,rfl,rfl,h⟩|⟨u,v,rfl,rfl,h⟩
  · rcases u with (u|u)|u <;> rcases v with (v|v)|v
    · simp [betaCorrMainEmbedding,blockBase]
    · exact False.elim (hSup _ _ h)
    · change ¬¬blockCross (betaR L) (betaX N) (L (.inr u)) (N (.inl v))
      rw [beta_block_cross]; exact fun h=>h trivial
    · exact False.elim (hSup _ _ ((hQ _ _).mp h))
    · simp [betaCorrMainEmbedding,blockBase]
    · simp [betaCorrMainEmbedding,blockBase]
    · change ¬¬blockCross (betaR L) (betaX N) (L (.inr v)) (N (.inl u))
      rw [beta_block_cross]; exact fun h=>h trivial
    · simp [betaCorrMainEmbedding,blockBase]
    · simp [betaCorrMainEmbedding,blockBase]
  · simp [betaCorrCenterEmbedding,blockBase]
theorem betaCorrection_star_disjoint {d β s a:ℕ} (L:(Option (Fin β)⊕Fin s)↪Fin d) (N:(Fin a⊕Fin β)↪Fin d)
 (Q:((Fin s⊕Fin β)⊕Fin a)→((Fin s⊕Fin β)⊕Fin a)→Prop):
 ∀ x y,betaCorrection L N Q x y→¬multiStar (fun i=>(betaR L i).disjSum (betaX N i)) (fun i=>Sum.inl (L (.inl i))) x y:=by
  intro x y h ht
  rcases h with ⟨u,v,rfl,rfl,h⟩|⟨u,v,rfl,rfl,h⟩
  · rcases beta_block_star_support L N _ _ ht with ⟨i,hi,_⟩|⟨i,hi,_⟩
    · exact betaCorr_disjoint L N u i hi
    · exact betaCorr_disjoint L N v i hi
  · obtain ⟨i,hi⟩:=ht
    have hu:u=i:=(betaR_mem L (.inl u) i).mp (inl_mem_disjSum.mp hi.1)
    have hv:v=i:=(betaR_mem L (.inl v) i).mp (inl_mem_disjSum.mp hi.2.1)
    exact hi.2.2.1 (congrArg (betaCorrCenterEmbedding L) (hu.trans hv.symm))
#print axioms betaCorrection_base_disjoint
#print axioms betaCorrection_star_disjoint
end ShapeReduction
