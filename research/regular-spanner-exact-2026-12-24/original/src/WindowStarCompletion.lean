import WindowStarLemmas
open Finset Classical
namespace ShapeReduction
theorem window_star_of_completion {d p:ℕ} (hd:1≤d) (hp:1≤p) (hpd:p≤d+1)
 (R X:Finset (Fin d)) (z:Fin d) (hz:z∈R)
 (hR0:∀ x∈R,x.val≠0) (hX0:∀ x∈X,x.val≠0)
 (S:(Fin d⊕Fin d)→(Fin d⊕Fin d)→Prop) (B:(Fin d⊕Fin d)→Fin p→Prop)
 (hSs:∀ x y,S x y↔S y x) (hSl:∀ x,¬S x x)
 (hSsupp:∀ x y,S x y→x∈(R.disjSum X).erase (.inl z)∧y∈(R.disjSum X).erase (.inl z))
 (hSdeg:∀ x,(univ.filter (S x)).card≤wingShort R X x)
 (hBdeg:∀ x,(univ.filter (B x)).card=wingShort R X x-(univ.filter (S x)).card)
 (hBcol:∀ y,(univ.filter (fun x=>B x y)).card=d+1-p):
 GoodSeed (d+p-1) (2*d+p) (2*p+2*d-2+(R.card+X.card-1)) := by
  classical
  let W:=Fin d⊕Fin d
  let V:=Fin d⊕Fin d⊕Fin p
  let U:=R.disjSum X
  let T:=selectedStar U (.inl z)
  let A:=fun x y=>wingForbiddenBase R X x y∨S x y
  let J:V→V→Prop:=wingLift T (fun _ _=>False) (fun _ _=>False)
  let F:V→V→Prop:=wingLift A B (fun x y=>x≠y)
  have hUz:(Sum.inl z:W)∈U:=by simp [U,hz]
  have hTsum:=selectedStarDegreeSum U (.inl z) hUz
  have hJsum:∑ x:V,(univ.filter (J x)).card=2*(R.card+X.card-1):=by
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
    simpa [T,U,card_disjSum] using hTsum
  have hJs:∀ x y:V,J x y↔J y x:=by
    rintro (x|(x|x)) (y|(y|y)) <;> simp [J,wingLift,T,selectedStar,ne_comm,or_comm,and_comm,and_left_comm,and_assoc]
  have hJl:∀ x:V,¬J x x:=by rintro (x|(x|x)) <;> simp [J,wingLift,T,selectedStar]
  have hJdis:∀ x y:V,J x y→¬lowSeedG x y:=by
    rintro (x|(x|x)) (y|(y|y)) <;> simp [J,wingLift,T,selectedStar,U,lowSeedG]
    intro hx hy _ _ _
    exact ⟨hR0 x hx,hR0 y hy⟩
  have hAcard (x:W):(univ.filter (A x)).card=(univ.filter (wingForbiddenBase R X x)).card+(univ.filter (S x)).card:=by
    have heq:univ.filter (A x)=(univ.filter (wingForbiddenBase R X x))∪(univ.filter (S x)):=by ext y; simp [A]
    have hD:Disjoint (univ.filter (wingForbiddenBase R X x)) (univ.filter (S x)):=by
      rw [disjoint_left]
      intro y hy hs
      obtain ⟨hxU,hyU⟩:=hSsupp x y (mem_filter.mp hs).2
      have h:= (mem_filter.mp hy).2
      rcases x with x|x <;> rcases y with y|y <;> simp [wingForbiddenBase] at h hxU hyU <;> tauto
    rw [heq,card_union_of_disjoint hD]
  have hWing (x:W):(univ.filter (A x)).card+(univ.filter (B x)).card=d:=by
    rw [hAcard,wingBaseDegree,hBdeg]
    have hS:=hSdeg x
    have hs:wingShort R X x≤d:=by
      rcases x with x|x
      · change (if x∈R then X.card else 0)≤d
        split_ifs
        · simpa using card_le_univ (s:=X)
        · omega
      · change (if x∈X then R.card else 0)≤d
        split_ifs
        · simpa using card_le_univ (s:=R)
        · omega
    omega
  have hFd:∀ x:V,(univ.filter (F x)).card=d:=by
    rintro (x|(x|x))
    · have hh:=wingLift_left_degree A B (fun x y:Fin p=>x≠y) x
      calc
        _ = _ := hh
        _ = d := by convert hWing (.inl x) using 2; congr 2
    · have hh:=wingLift_right_degree A B (fun x y:Fin p=>x≠y) x
      calc
        _ = _ := hh
        _ = d := by convert hWing (.inr x) using 2; congr 2
    · have hh:=wingLift_common_degree A B (fun x y:Fin p=>x≠y) x
      have heq:(univ.filter (fun y:Fin p=>x≠y))=univ.erase x:=by ext y; simp [ne_comm]
      have hcc:(@Finset.filter (Fin p) (fun y=>x≠y) (fun _=>Classical.propDecidable _) univ).card=p-1:=by
        convert congrArg Finset.card heq using 1 <;> simp [card_erase_of_mem (mem_univ _)]
      rw [hBcol,hcc] at hh
      exact hh.trans (by omega)
  have hAs:∀ x y:W,A x y↔A y x:=by rintro (x|x) (y|y) <;> simp [A,wingForbiddenBase,hSs]
  have hAl:∀ x:W,¬A x x:=by rintro (x|x) <;> simp [A,wingForbiddenBase,hSl]
  have hFs:∀ x y:V,F x y↔F y x:=by rintro (x|(x|x)) (y|(y|y)) <;> simp [F,wingLift,hAs,ne_comm]
  have hFl:∀ x:V,¬F x x:=by rintro (x|(x|x)) <;> simp [F,wingLift,hAl]
  have hBsupport (x:W) (y:Fin p) (h:B x y):x∈R.disjSum X:=by
    by_contra hn
    have hB:=hBdeg x
    have hs:wingShort R X x=0:=by
      rcases x with x|x
      · have hnR:x∉R:=fun h=>hn (Finset.inl_mem_disjSum.mpr h)
        simp [wingShort,hnR]
      · have hnX:x∉X:=fun h=>hn (Finset.inr_mem_disjSum.mpr h)
        simp [wingShort,hnX]
    simp [hs] at hB
    exact hB h
  have hFbase:∀ x y:V,lowSeedG x y→¬F x y:=by
    rintro (x|(x|x)) (y|(y|y)) <;> simp [F,wingLift,A,wingForbiddenBase,lowSeedG]
    · intro hne hh hs
      obtain ⟨hx,hy⟩:=hSsupp (.inl x) (.inl y) hs
      have hxR:x∈R:=by simpa using (mem_erase.mp hx).2
      have hyR:y∈R:=by simpa using (mem_erase.mp hy).2
      exact hh.elim (hR0 x hxR) (hR0 y hyR)
    · intro h0 hb
      exact hR0 x (Finset.inl_mem_disjSum.mp (hBsupport (.inl x) y hb)) h0
    · intro hne hh hs
      obtain ⟨hx,hy⟩:=hSsupp (.inr x) (.inr y) hs
      have hxR:x∈X:=by simpa using (mem_erase.mp hx).2
      have hyR:y∈X:=by simpa using (mem_erase.mp hy).2
      exact hh.elim (hX0 x hxR) (hX0 y hyR)
    · intro h0 hb
      exact hX0 x (Finset.inr_mem_disjSum.mp (hBsupport (.inr x) y hb)) h0
    · intro h0 hb
      exact hR0 y (Finset.inl_mem_disjSum.mp (hBsupport (.inl y) x hb)) h0
    · intro h0 hb
      exact hX0 y (Finset.inr_mem_disjSum.mp (hBsupport (.inr y) x hb)) h0
  have hFJ:∀ x y:V,J x y→¬F x y:=by
    rintro (x|(x|x)) (y|(y|y)) <;> simp [J,T,U,selectedStar,F,wingLift,A,wingForbiddenBase]
    · intro hx hy hne hc hs
      have hh:=hSsupp _ _ hs
      simp at hh
      tauto
    · intro hx hy he
      refine ⟨⟨hx,hy⟩,?_⟩
      intro hs
      have hh:=hSsupp _ _ hs
      simp [he] at hh
    · intro hx hy he
      refine ⟨⟨hy,hx⟩,?_⟩
      intro hs
      have hh:=hSsupp _ _ hs
      simp [he] at hh
  have hc:∀ x y:Fin d,¬F (.inl x) (.inr (.inl y))→
      (lowSeedG (m:=p) (.inl x) (.inr (.inl y))∨J (.inl x) (.inr (.inl y)))∨
      ∃ v,(lowSeedG (.inl x) v∨J (.inl x) v)∧(lowSeedG v (.inr (.inl y))∨J v (.inr (.inl y))) := by
    intro x y h
    have hx:x∈R∧y∈X:=by
      by_contra hn
      exact h (Or.inl hn)
    by_cases he:x=z
    · exact Or.inl (Or.inr (by simp [J,T,wingLift,U,selectedStar,hz,hx.2,he]))
    · exact Or.inr ⟨.inl z,Or.inr (by simp [J,T,wingLift,U,selectedStar,hx.1,hz,he]),Or.inr (by simp [J,T,wingLift,U,selectedStar,hz,hx.2])⟩
  exact window_seed_frame d p (R.card+X.card-1) hd hp J F hJs hJl hJdis hJsum hFs hFl hFd hFbase hFJ hc
#print axioms window_star_of_completion
end ShapeReduction
