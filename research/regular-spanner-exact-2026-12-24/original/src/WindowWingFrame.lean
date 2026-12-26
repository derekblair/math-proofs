import WindowStarCompletion
open Finset Classical
namespace ShapeReduction
def wingNonhub {d:ℕ}:Fin d⊕Fin d→Prop
 | .inl x=>x.val≠0
 | .inr x=>x.val≠0
theorem window_wing_frame {d p e:ℕ} (hd:1≤d) (hp:1≤p) (hpd:p≤d+1)
 (T A:(Fin d⊕Fin d)→(Fin d⊕Fin d)→Prop) (B:(Fin d⊕Fin d)→Fin p→Prop)
 (hTs:∀ x y,T x y↔T y x) (hTl:∀ x,¬T x x)
 (hTn:∀ x y,T x y→wingNonhub x∧wingNonhub y)
 (hTsum:∑ x,(univ.filter (T x)).card=2*e)
 (hAs:∀ x y,A x y↔A y x) (hAl:∀ x,¬A x x)
 (hAL:∀ x y,A (.inl x) (.inl y)→x.val≠0∧y.val≠0)
 (hAR:∀ x y,A (.inr x) (.inr y)→x.val≠0∧y.val≠0)
 (hBn:∀ x y,B x y→wingNonhub x)
 (hWing:∀ x,(univ.filter (A x)).card+(univ.filter (B x)).card=d)
 (hBcol:∀ y,(univ.filter (fun x=>B x y)).card=d+1-p)
 (hAT:∀ x y,T x y→¬A x y)
 (hCov:∀ x y:Fin d,¬A (.inl x) (.inr y)→T (.inl x) (.inr y)∨∃ z,T (.inl x) z∧T z (.inr y)):
 GoodSeed (d+p-1) (2*d+p) (2*p+2*d-2+e) := by
  classical
  let W:=Fin d⊕Fin d
  let V:=Fin d⊕Fin d⊕Fin p
  let J:V→V→Prop:=wingLift T (fun _ _=>False) (fun _ _=>False)
  let F:V→V→Prop:=wingLift A B (fun x y=>x≠y)
  have hJsum:∑ x:V,(univ.filter (J x)).card=2*e:=by
    have hL (x:Fin d):(univ.filter (J (.inl x))).card=(univ.filter (T (.inl x))).card:=by
      have hh:=wingLift_left_degree T (fun _ (_:Fin p)=>False) (fun _ _=>False) x
      have hf:(@Finset.filter (Fin p) (fun _=>False) (fun _=>Classical.propDecidable _) univ).card=0:=by
        apply card_eq_zero.mpr
        ext y
        simp
      rw [hf,add_zero] at hh
      exact hh
    have hR (x:Fin d):(univ.filter (J (.inr (.inl x)))).card=(univ.filter (T (.inr x))).card:=by
      have hh:=wingLift_right_degree T (fun _ (_:Fin p)=>False) (fun _ _=>False) x
      have hf:(@Finset.filter (Fin p) (fun _=>False) (fun _=>Classical.propDecidable _) univ).card=0:=by
        apply card_eq_zero.mpr
        ext y
        simp
      rw [hf,add_zero] at hh
      exact hh
    have hP (x:Fin p):(univ.filter (J (.inr (.inr x)))).card=0:=by
      have hh:univ.filter (J (.inr (.inr x)))=∅:=by ext y; cases y with | inl y=>simp [J,wingLift] | inr y=>cases y <;> simp [J,wingLift]
      rw [hh,card_empty]
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp_rw [hL,hR,hP]
    rw [sum_const_zero,add_zero]
    rw [Fintype.sum_sum_type] at hTsum
    exact hTsum
  have hJs:∀ x y:V,J x y↔J y x:=by
    rintro (x|(x|x)) (y|(y|y)) <;> simp [J,wingLift,hTs]
  have hJl:∀ x:V,¬J x x:=by rintro (x|(x|x)) <;> simp [J,wingLift,hTl]
  have hJdis:∀ x y:V,J x y→¬lowSeedG x y:=by
    rintro (x|(x|x)) (y|(y|y)) <;> simp [J,wingLift,lowSeedG]
    · intro h _
      exact hTn _ _ h
    · intro h _
      exact hTn _ _ h
  have hFd:∀ x:V,(univ.filter (F x)).card=d:=by
    rintro (x|(x|x))
    · have hh:=wingLift_left_degree A B (fun x y:Fin p=>x≠y) x
      calc
        _ = _ := hh
        _ = d := by convert hWing (.inl x) using 2
    · have hh:=wingLift_right_degree A B (fun x y:Fin p=>x≠y) x
      calc
        _ = _ := hh
        _ = d := by convert hWing (.inr x) using 2
    · have hh:=wingLift_common_degree A B (fun x y:Fin p=>x≠y) x
      have heq:(univ.filter (fun y:Fin p=>x≠y))=univ.erase x:=by ext y; simp [ne_comm]
      have hcc:(@Finset.filter (Fin p) (fun y=>x≠y) (fun _=>Classical.propDecidable _) univ).card=p-1:=by
        convert congrArg Finset.card heq using 1 <;> simp [card_erase_of_mem (mem_univ _)]
      rw [hBcol,hcc] at hh
      exact hh.trans (by omega)
  have hFs:∀ x y:V,F x y↔F y x:=by rintro (x|(x|x)) (y|(y|y)) <;> simp [F,wingLift,hAs,ne_comm]
  have hFl:∀ x:V,¬F x x:=by rintro (x|(x|x)) <;> simp [F,wingLift,hAl]
  have hFbase:∀ x y:V,lowSeedG x y→¬F x y:=by
    rintro (x|(x|x)) (y|(y|y)) <;> simp [F,wingLift,lowSeedG]
    · intro _ hh ha
      exact hh.elim (hAL _ _ ha).1 (hAL _ _ ha).2
    · intro h0 hb
      exact hBn _ _ hb h0
    · intro _ hh ha
      exact hh.elim (hAR _ _ ha).1 (hAR _ _ ha).2
    · intro h0 hb
      exact hBn _ _ hb h0
    · intro h0 hb
      exact hBn _ _ hb h0
    · intro h0 hb
      exact hBn _ _ hb h0
  have hFJ:∀ x y:V,J x y→¬F x y:=by
    rintro (x|(x|x)) (y|(y|y)) <;> simp [J,F,wingLift] <;> exact hAT _ _
  have hc:∀ x y:Fin d,¬F (.inl x) (.inr (.inl y))→
      (lowSeedG (m:=p) (.inl x) (.inr (.inl y))∨J (.inl x) (.inr (.inl y)))∨
      ∃ v,(lowSeedG (.inl x) v∨J (.inl x) v)∧(lowSeedG v (.inr (.inl y))∨J v (.inr (.inl y))) := by
    intro x y h
    rcases hCov x y h with h1|⟨z,h1,h2⟩
    · exact Or.inl (Or.inr h1)
    · rcases z with z|z
      · exact Or.inr ⟨.inl z,Or.inr h1,Or.inr h2⟩
      · exact Or.inr ⟨.inr (.inl z),Or.inr h1,Or.inr h2⟩
  exact window_seed_frame d p e hd hp J F hJs hJl hJdis hJsum hFs hFl hFd hFbase hFJ hc
#print axioms window_wing_frame
end ShapeReduction
