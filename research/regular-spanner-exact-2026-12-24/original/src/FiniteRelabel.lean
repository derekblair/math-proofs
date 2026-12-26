import AnchorEight
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
noncomputable section
variable {n:ℕ}
theorem relabel_histogram {α β γ:Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (f:α→γ) (g:β→γ)
    (h:∀ c,(univ.filter (fun x=>f x=c)).card=(univ.filter (fun y=>g y=c)).card) :
    ∃ e:α≃β, ∀ x,g (e x)=f x := by
  classical
  let E:∀ c,{x:α // f x=c}≃{y:β // g y=c}:=fun c=>Fintype.equivOfCardEq (by rw [Fintype.card_subtype,Fintype.card_subtype]; exact h c)
  exact ⟨Equiv.ofFiberEquiv E,Equiv.ofFiberEquiv_map E⟩
def relabelAdj (A:Fin n→Fin n→Bool) (e:Fin n≃Fin n) (x y:Fin n):Bool:=A (e x) (e y)
def relabelRel (Q:Fin n→Fin n→Prop) (e:Fin n≃Fin n) (x y:Fin n):Prop:=Q (e x) (e y)
theorem relabelRel_degree (Q:Fin n→Fin n→Prop) (e:Fin n≃Fin n) (x:Fin n):
    (univ.filter (relabelRel Q e x)).card=(univ.filter (Q (e x))).card := by
  apply card_bij (fun y _=>e y)
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
  · intro a _ b _ h
    exact e.injective h
  · intro y hy
    refine ⟨e.symm y,mem_filter.mpr ⟨mem_univ _,?_⟩,e.apply_symm_apply y⟩
    simpa [relabelRel] using (mem_filter.mp hy).2
theorem relabelAdj_degree (A:Fin n→Fin n→Bool) (e:Fin n≃Fin n) (x:Fin n):
    GraphClassRows.d (relabelAdj A e) x=GraphClassRows.d A (e x) := by
  rw [←nbr_card,←nbr_card]
  apply card_bij (fun y _=>e y)
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
  · intro a _ b _ h
    exact e.injective h
  · intro y hy
    refine ⟨e.symm y,mem_filter.mpr ⟨mem_univ _,?_⟩,e.apply_symm_apply y⟩
    have hh:A (e x) y=true:=(mem_filter.mp hy).2
    simpa [relabelAdj] using hh
theorem relabelAdj_edges (A:Fin n→Fin n→Bool) (e:Fin n≃Fin n)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false) :
    (edgeSet (relabelAdj A e)).card=(edgeSet A).card:=by
  have h1:=degreeSumEdges A hs hl
  have h2:=degreeSumEdges (relabelAdj A e) (fun x y=>hs _ _) (fun x=>hl _)
  simp_rw [relabelAdj_degree A e] at h2
  have hh:=Fintype.sum_equiv e (fun x=>GraphClassRows.d A (e x)) (GraphClassRows.d A) (fun _=>rfl)
  omega
theorem relabel_seed (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) (e:Fin n≃Fin n) {k d:ℕ}
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hQs:∀ x y,Q x y↔Q y x) (hQl:∀ x,¬Q x x)
    (hQd:∀ x,(univ.filter (Q x)).card=k)
    (hAQ:∀ x y,A x y=true→Q x y)
    (hCov:∀ x y,Q x y → stripNear A univ x y)
    (he:(edgeSet A).card=d) :
    (∀ x y,relabelAdj A e x y=relabelAdj A e y x) ∧
    (∀ x,relabelAdj A e x x=false) ∧
    (∀ x y,relabelRel Q e x y↔relabelRel Q e y x) ∧
    (∀ x,¬relabelRel Q e x x) ∧
    (∀ x,(univ.filter (relabelRel Q e x)).card=k) ∧
    (∀ x y,relabelAdj A e x y=true → relabelRel Q e x y) ∧
    (∀ x y,relabelRel Q e x y → stripNear (relabelAdj A e) univ x y) ∧
    (edgeSet (relabelAdj A e)).card=d := by
  refine ⟨fun _ _=>hs _ _,fun _=>hl _,fun _ _=>hQs _ _,fun _=>hQl _,fun x=>(relabelRel_degree Q e x).trans (hQd _),fun _ _ h=>hAQ _ _ h,?_,(relabelAdj_edges A e hs hl).trans he⟩
  intro x y h
  rcases hCov (e x) (e y) h with h|h|⟨z,_,h1,h2⟩
  · exact Or.inl (e.injective h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨e.symm z,mem_univ _,by simpa [relabelAdj] using h1,by simpa [relabelAdj] using h2⟩)
#print axioms relabel_histogram
#print axioms relabel_seed
end
end ShapeReduction
