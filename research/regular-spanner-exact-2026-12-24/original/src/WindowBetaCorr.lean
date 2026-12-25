import WindowBetaDegree
open Finset Classical
namespace ShapeReduction
def betaCorrMainEmbedding {d β s a:ℕ} (L:(Option (Fin β)⊕Fin s)↪Fin d) (N:(Fin a⊕Fin β)↪Fin d):
 ((Fin s⊕Fin β)⊕Fin a)↪(Fin d⊕Fin d):=
 ⟨fun x=>match x with
  | .inl (.inl u)=>.inl (L (.inr u))
  | .inl (.inr u)=>.inr (N (.inr u))
  | .inr u=>.inr (N (.inl u)),by
    rintro ((x|x)|x) ((y|y)|y) h
    · exact congrArg Sum.inl (congrArg Sum.inl (Sum.inr.inj (L.injective (Sum.inl.inj h))))
    · cases h
    · cases h
    · cases h
    · exact congrArg Sum.inl (congrArg Sum.inr (Sum.inr.inj (N.injective (Sum.inr.inj h))))
    · have he:=N.injective (Sum.inr.inj h)
      cases he
    · cases h
    · have he:=N.injective (Sum.inr.inj h)
      cases he
    · exact congrArg Sum.inr (Sum.inl.inj (N.injective (Sum.inr.inj h)))
 ⟩
def betaCorrCenterEmbedding {d β s:ℕ} (L:(Option (Fin β)⊕Fin s)↪Fin d):
 Option (Fin β)↪(Fin d⊕Fin d):=
 ⟨fun i=>.inl (L (.inl i)),fun _ _ h=>Sum.inl.inj (L.injective (Sum.inl.inj h))⟩
theorem betaCorr_disjoint {d β s a:ℕ} (L:(Option (Fin β)⊕Fin s)↪Fin d) (N:(Fin a⊕Fin β)↪Fin d):
 ∀ u v,betaCorrMainEmbedding L N u≠betaCorrCenterEmbedding L v:=by
  rintro ((u|u)|u) v h
  · have he:=L.injective (Sum.inl.inj h)
    cases he
  · cases h
  · cases h
def betaCorrection {d β s a:ℕ} (L:(Option (Fin β)⊕Fin s)↪Fin d) (N:(Fin a⊕Fin β)↪Fin d)
 (Q:((Fin s⊕Fin β)⊕Fin a)→((Fin s⊕Fin β)⊕Fin a)→Prop)
 (x y:Fin d⊕Fin d):Prop:=
 liftRelation (betaCorrMainEmbedding L N) Q x y∨liftRelation (betaCorrCenterEmbedding L) optionStar x y
theorem betaCorrection_main_degree {d β s a:ℕ} (L:(Option (Fin β)⊕Fin s)↪Fin d) (N:(Fin a⊕Fin β)↪Fin d)
 (Q:((Fin s⊕Fin β)⊕Fin a)→((Fin s⊕Fin β)⊕Fin a)→Prop) (u:(Fin s⊕Fin β)⊕Fin a):
 (univ.filter (betaCorrection L N Q (betaCorrMainEmbedding L N u))).card=(univ.filter (Q u)).card:=by
  classical
  let f:=betaCorrMainEmbedding L N
  let g:=betaCorrCenterEmbedding L
  have hh:=lift_union_degree f g Q optionStar (betaCorr_disjoint L N) (f u)
  rw [liftRelation_degree,liftRelation_degree_outside g optionStar _ (fun v h=>betaCorr_disjoint L N u v h.symm),add_zero] at hh
  convert hh using 1
  congr 2
theorem betaCorrection_center_degree {d β s a:ℕ} (L:(Option (Fin β)⊕Fin s)↪Fin d) (N:(Fin a⊕Fin β)↪Fin d)
 (Q:((Fin s⊕Fin β)⊕Fin a)→((Fin s⊕Fin β)⊕Fin a)→Prop) (u:Option (Fin β)):
 (univ.filter (betaCorrection L N Q (betaCorrCenterEmbedding L u))).card=(univ.filter (optionStar u)).card:=by
  classical
  let f:=betaCorrMainEmbedding L N
  let g:=betaCorrCenterEmbedding L
  have hh:=lift_union_degree f g Q optionStar (betaCorr_disjoint L N) (g u)
  rw [liftRelation_degree,liftRelation_degree_outside f Q _ (fun v h=>betaCorr_disjoint L N v u h),zero_add] at hh
  convert hh using 1
  congr 2
#print axioms betaCorrection_main_degree
#print axioms betaCorrection_center_degree
end ShapeReduction
