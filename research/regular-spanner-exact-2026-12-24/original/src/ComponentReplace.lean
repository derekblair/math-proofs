import ComponentActual
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
noncomputable section
variable {n:ℕ}
noncomputable def compReplace (A:Fin n→Fin n→Bool) {G:SimpleGraph (Fin n)} (C:G.ConnectedComponent)
    (B:Fin (Fintype.card C.supp)→Fin (Fintype.card C.supp)→Bool) (x y:Fin n) : Bool :=
  if hx:x∈C.supp then if hy:y∈C.supp then B ((compToFin C).symm ⟨x,hx⟩) ((compToFin C).symm ⟨y,hy⟩) else A x y else A x y
theorem compReplace_symm (A:Fin n→Fin n→Bool) {G:SimpleGraph (Fin n)} (C:G.ConnectedComponent)
    (B:Fin (Fintype.card C.supp)→Fin (Fintype.card C.supp)→Bool)
    (hs:∀ x y,A x y=A y x) (hb:∀ x y,B x y=B y x) :
    ∀ x y,compReplace A C B x y=compReplace A C B y x := by
  intro x y
  by_cases hx:x∈C.supp <;> by_cases hy:y∈C.supp <;> simp [compReplace,hx,hy,hs,hb]
theorem compReplace_loop (A:Fin n→Fin n→Bool) {G:SimpleGraph (Fin n)} (C:G.ConnectedComponent)
    (B:Fin (Fintype.card C.supp)→Fin (Fintype.card C.supp)→Bool)
    (hl:∀ x,A x x=false) (hb:∀ x,B x x=false) :
    ∀ x,compReplace A C B x x=false := by
  intro x
  by_cases hx:x∈C.supp <;> simp [compReplace,hx,hl,hb]
theorem compReplace_internal (A:Fin n→Fin n→Bool) {G:SimpleGraph (Fin n)} (C:G.ConnectedComponent)
    (B:Fin (Fintype.card C.supp)→Fin (Fintype.card C.supp)→Bool)
    (x y:Fin (Fintype.card C.supp)) :
    compReplace A C B (compToFin C x).val (compToFin C y).val=B x y := by
  simp [compReplace,(compToFin C x).property,(compToFin C y).property]
theorem compReplace_admissible (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (C:(cg A hs hl).ConnectedComponent)
    (B:Fin (Fintype.card C.supp)→Fin (Fintype.card C.supp)→Bool)
    (hBQ:∀ x y,B x y=true→Q (compToFin C x).val (compToFin C y).val)
    (hBcover:∀ x y,Q (compToFin C x).val (compToFin C y).val→stripNear B univ x y) :
    (∀ x y,compReplace A C B x y=true→Q x y) ∧
    (∀ x y,Q x y→stripNear (compReplace A C B) univ x y) := by
  constructor
  · intro x y h
    by_cases hx:x∈C.supp <;> by_cases hy:y∈C.supp
    · have h' : B ((compToFin C).symm ⟨x,hx⟩) ((compToFin C).symm ⟨y,hy⟩)=true := by simpa [compReplace,hx,hy] using h
      simpa using hBQ _ _ h'
    · exact hAQ _ _ (by simpa [compReplace,hx,hy] using h)
    · exact hAQ _ _ (by simpa [compReplace,hx] using h)
    · exact hAQ _ _ (by simpa [compReplace,hx] using h)
  · intro x y h
    by_cases hx:x∈C.supp
    · have hy:=comp_q_closed A hs hl Q hcover C hx h
      let a:Fin (Fintype.card C.supp):=(compToFin C).symm ⟨x,hx⟩
      let b:Fin (Fintype.card C.supp):=(compToFin C).symm ⟨y,hy⟩
      have ha:(compToFin C a).val=x:=by simp [a]
      have hb:(compToFin C b).val=y:=by simp [b]
      have h':Q (compToFin C a).val (compToFin C b).val:=by simpa [ha,hb] using h
      rcases hBcover a b h' with hab|hab|⟨z,_,haz,hzb⟩
      · exact Or.inl (by rw [←ha,←hb,hab])
      · exact Or.inr (Or.inl (by rw [←ha,←hb,compReplace_internal]; exact hab))
      · refine Or.inr (Or.inr ⟨(compToFin C z).val,mem_univ _,?_,?_⟩)
        · rw [←ha,compReplace_internal]; exact haz
        · rw [←hb,compReplace_internal]; exact hzb
    · rcases hcover x y h with hxy|hxy|⟨z,_,hxz,hzy⟩
      · exact Or.inl hxy
      · exact Or.inr (Or.inl (by simpa [compReplace,hx] using hxy))
      · have hz:z∉C.supp:=fun hz=>hx (C.mem_supp_of_adj_mem_supp hz (by change A z x=true; rw [hs]; exact hxz))
        exact Or.inr (Or.inr ⟨z,mem_univ _,by simpa [compReplace,hx] using hxz,by simpa [compReplace,hz] using hzy⟩)
theorem compReplace_edge_count (A:Fin n→Fin n→Bool)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (C:(cg A hs hl).ConnectedComponent)
    (B:Fin (Fintype.card C.supp)→Fin (Fintype.card C.supp)→Bool)
    (hb:∀ x y,B x y=B y x) (hbl:∀ x,B x x=false) :
    (edgeSet (compReplace A C B)).card+
       (edgeSet (fun x y=>A (compToFin C x).val (compToFin C y).val)).card=
    (edgeSet A).card+(edgeSet B).card := by
  let G:=cg A hs hl
  let I:=G.ConnectedComponent
  let D:=compReplace A C B
  let F:=fun x y=>A (compToFin C x).val (compToFin C y).val
  have hdegB : ∀ x,GraphClassRows.d D (compToFin C x).val=GraphClassRows.d B x := by
    intro x
    rw [←nbr_card,←nbr_card]
    symm
    apply Finset.card_bij (fun y _=>(compToFin C y).val)
    · intro y hy
      have hxy:B x y=true:=by simpa [nbr] using hy
      simp [nbr,D,compReplace_internal,hxy]
    · intro y _ z _ he
      exact (compToFin C).injective (Subtype.ext he)
    · intro y hy
      have hxy:D (compToFin C x).val y=true:=by simpa [nbr] using hy
      have hyC:y∈C.supp:=by
        by_contra hn
        have hA:A (compToFin C x).val y=true:=by simpa [D,compReplace,(compToFin C x).property,hn] using hxy
        exact hn (C.mem_supp_of_adj_mem_supp (compToFin C x).property hA)
      let yC:C.supp:=⟨y,hyC⟩
      let z:Fin (Fintype.card C.supp):=(compToFin C).symm yC
      have hz:(compToFin C z).val=y:=by simp [z,yC]
      refine ⟨z,?_,hz⟩
      have h':D (compToFin C x).val (compToFin C z).val=true:=by rwa [hz]
      simpa [nbr,D,compReplace_internal] using h'
  have hdegF : ∀ x,GraphClassRows.d A (compToFin C x).val=GraphClassRows.d F x := by
    intro x
    rw [←nbr_card,←nbr_card]
    symm
    apply Finset.card_bij (fun y _=>(compToFin C y).val)
    · intro y hy
      simpa [nbr,F] using hy
    · intro y _ z _ h
      exact (compToFin C).injective (Subtype.ext h)
    · intro y hy
      have hxy:A (compToFin C x).val y=true:=by simpa [nbr] using hy
      have hyC:=C.mem_supp_of_adj_mem_supp (compToFin C x).property hxy
      let yC:C.supp:=⟨y,hyC⟩
      refine ⟨(compToFin C).symm yC,?_,?_⟩
      · simp [nbr,F,yC,hxy]
      · simp [yC]
  let g:=fun J:I=>∑ x:Fin (Fintype.card J.supp),GraphClassRows.d A (compToFin J x).val
  let h:=fun J:I=>∑ x:Fin (Fintype.card J.supp),GraphClassRows.d D (compToFin J x).val
  have hrest:∀ J:I,J≠C→h J=g J:=by
    intro J hJC
    apply sum_congr rfl
    intro x _
    have hx:(compToFin J x).val∉C.supp:=by
      intro hC
      exact hJC (J.eq_of_common_vertex (compToFin J x).property hC)
    rw [←nbr_card,←nbr_card]
    congr 1
    ext y
    simp [nbr,D,compReplace,hx]
  have hgC:g C=2*(edgeSet F).card:=by
    dsimp [g]
    simp_rw [hdegF]
    exact degreeSumEdges F (fun x y=>hs _ _) (fun x=>hl _)
  have hhC:h C=2*(edgeSet B).card:=by
    dsimp [h]
    simp_rw [hdegB]
    exact degreeSumEdges B hb hbl
  have hgs : (∑ J:I,g J)=2*(edgeSet A).card :=
    (comp_sum (G:=G) (GraphClassRows.d A)).trans (degreeSumEdges A hs hl)
  have hhs : (∑ J:I,h J)=2*(edgeSet D).card :=
    (comp_sum (G:=G) (GraphClassRows.d D)).trans (degreeSumEdges D (compReplace_symm A C B hs hb) (compReplace_loop A C B hl hbl))
  have hrestSum : (∑ J∈(univ:Finset I).erase C,h J)=(∑ J∈(univ:Finset I).erase C,g J) :=
    sum_congr rfl (fun J hJ=>hrest J (mem_erase.mp hJ).1)
  have h1:=Finset.sum_erase_add (s:=(univ:Finset I)) g (mem_univ C)
  have h2:=Finset.sum_erase_add (s:=(univ:Finset I)) h (mem_univ C)
  rw [hgC,hgs] at h1
  rw [hhC,hhs,hrestSum] at h2
  change (edgeSet D).card+(edgeSet F).card=(edgeSet A).card+(edgeSet B).card
  omega
theorem component_minimal (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hmin:∀ A':Fin n→Fin n→Bool,
      (∀ x y,A' x y=A' y x)→(∀ x,A' x x=false)→
      (∀ x y,A' x y=true→Q x y)→(∀ x y,Q x y→stripNear A' univ x y)→
      (edgeSet A).card≤(edgeSet A').card)
    (C:(cg A hs hl).ConnectedComponent)
    (B:Fin (Fintype.card C.supp)→Fin (Fintype.card C.supp)→Bool)
    (hb:∀ x y,B x y=B y x) (hbl:∀ x,B x x=false)
    (hBQ:∀ x y,B x y=true→Q (compToFin C x).val (compToFin C y).val)
    (hBcover:∀ x y,Q (compToFin C x).val (compToFin C y).val→stripNear B univ x y) :
    (edgeSet (fun x y=>A (compToFin C x).val (compToFin C y).val)).card≤(edgeSet B).card := by
  obtain ⟨hAQ',hC'⟩:=compReplace_admissible A Q hs hl hAQ hcover C B hBQ hBcover
  have h1:=hmin (compReplace A C B) (compReplace_symm A C B hs hb)
    (compReplace_loop A C B hl hbl) hAQ' hC'
  have h2:=compReplace_edge_count A hs hl C B hb hbl
  omega
#print axioms component_minimal
#print axioms compReplace_edge_count
#print axioms compReplace_symm
#print axioms compReplace_loop
#print axioms compReplace_internal
#print axioms compReplace_admissible
end
end ShapeReduction
