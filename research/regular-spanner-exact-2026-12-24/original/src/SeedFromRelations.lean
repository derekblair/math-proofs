import RegularRelationExists
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
theorem goodSeed_of_relations {V:Type*} [Fintype V] [DecidableEq V]
 (G F:V→V→Prop) {k d e:ℕ}
 (hn:Fintype.card V=k+1+d)
 (hGs:∀ x y,G x y↔G y x) (hGl:∀ x,¬G x x)
 (hFs:∀ x y,F x y↔F y x) (hFl:∀ x,¬F x x)
 (hFd:∀ x,(univ.filter (F x)).card=d)
 (hdis:∀ x y,G x y→¬F x y)
 (hCov:∀ x y,x≠y→¬F x y→G x y∨∃ z,G x z∧G z y)
 (hcount:∑ x:V,(univ.filter (G x)).card=2*e) :
 GoodSeed k (Fintype.card V) e := by
  classical
  let E:=Fintype.equivFin V
  let A:Fin (Fintype.card V)→Fin (Fintype.card V)→Bool:=fun x y=>decide (G (E.symm x) (E.symm y))
  let Q:Fin (Fintype.card V)→Fin (Fintype.card V)→Prop:=fun x y=>x≠y∧¬F (E.symm x) (E.symm y)
  have hAs:∀ x y,A x y=A y x:=by intro x y; simp [A,hGs (E.symm x) (E.symm y)]
  have hAl:∀ x,A x x=false:=by intro x; simp [A,hGl]
  have hQs:∀ x y,Q x y↔Q y x:=by intro x y; exact and_congr ne_comm (not_congr (hFs _ _))
  have hQl:∀ x,¬Q x x:=by intro x; simp [Q]
  have hfilter (R:V→V→Prop) (x:Fin (Fintype.card V)) :
      (univ.filter (fun y=>R (E.symm x) (E.symm y))).card=(univ.filter (R (E.symm x))).card := by
    apply card_bij (fun y _=>E.symm y)
    · intro y hy
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
    · intro a _ b _ h
      exact E.symm.injective h
    · intro y hy
      exact ⟨E y,mem_filter.mpr ⟨mem_univ _,by simpa using (mem_filter.mp hy).2⟩,E.symm_apply_apply y⟩
  have hQd:∀ x,(univ.filter (Q x)).card=k:=by
    intro x
    let W:=univ.filter (fun y=>F (E.symm x) (E.symm y))
    have hW:W.card=d:=(hfilter F x).trans (hFd _)
    have hx:x∉W:=by simp [W,hFl]
    have hEq:univ.filter (Q x)=univ\insert x W:=by
      ext y
      simp [Q,W,ne_comm]
    rw [hEq,card_sdiff_of_subset (subset_univ _),card_insert_of_notMem hx,hW,card_univ,Fintype.card_fin]
    omega
  have hAQ:∀ x y,A x y=true→Q x y:=by
    intro x y h
    have hG:G (E.symm x) (E.symm y):=by simpa [A] using h
    exact ⟨fun h=>hGl _ (h ▸ hG),hdis _ _ hG⟩
  have hcover:∀ x y,Q x y→stripNear A univ x y:=by
    intro x y h
    rcases hCov (E.symm x) (E.symm y) (fun hh=>h.1 (E.symm.injective hh)) h.2 with h|⟨z,h1,h2⟩
    · exact Or.inr (Or.inl (by simpa [A] using h))
    · exact Or.inr (Or.inr ⟨E z,mem_univ _,by simpa [A] using h1,by simpa [A] using h2⟩)
  have hAd (x:Fin (Fintype.card V)):GraphClassRows.d A x=(univ.filter (G (E.symm x))).card:=by
    rw [←nbr_card]
    simpa [nbr,A] using hfilter G x
  have hsum:=degreeSumEdges A hAs hAl
  simp_rw [hAd] at hsum
  have hEq:=Fintype.sum_equiv E.symm (fun x:Fin (Fintype.card V)=>(univ.filter (G (E.symm x))).card) (fun x:V=>(univ.filter (G x)).card) (fun _=>rfl)
  have hEdge:(edgeSet A).card=e:=by omega
  refine ⟨A,Q,hAs,hAl,hQs,hQl,?_,hAQ,hcover,hEdge⟩
  intro x
  convert hQd x using 1
  congr 1
  ext y
  simp
#print axioms goodSeed_of_relations
end ShapeReduction
