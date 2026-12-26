import MatchingRelationSubset
open Finset Classical
namespace ShapeReduction
theorem cyclic_bipartite_allocation_on {V:Type*} [Fintype V] [DecidableEq V] {p j:ℕ}
 (a:V→ℕ) (ha:∀ x,a x≤p) (hs:∑ x,a x=j*p) :
 ∃ B:V→Fin p→Prop,(∀ x,(univ.filter (B x)).card=a x)∧
 (∀ y,(univ.filter (fun x=>B x y)).card=j) := by
  classical
  let E:=Fintype.equivFin V
  let f:=fun x:Fin (Fintype.card V)=>a (E.symm x)
  have hsum:∑ x,f x=j*p:=by
    have hh:=Fintype.sum_equiv E.symm f a (fun _=>rfl)
    rw [hh,hs]
  obtain ⟨B,hrow,hcol⟩:=cyclic_bipartite_allocation f (fun x=>ha _) hsum
  let R:V→Fin p→Prop:=fun x y=>B (E x) y
  refine ⟨R,?_,?_⟩
  · intro x
    simpa [f,R] using hrow (E x)
  · intro y
    have hh:(univ.filter (fun x=>R x y)).card=(univ.filter (fun x=>B x y)).card:=by
      apply card_bij (fun x _=>E x)
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
      · intro x _ z _ h
        exact E.injective h
      · intro x hx
        exact ⟨E.symm x,mem_filter.mpr ⟨mem_univ _,by simpa [R] using (mem_filter.mp hx).2⟩,E.apply_symm_apply x⟩
    exact hh.trans (hcol y)
#print axioms cyclic_bipartite_allocation_on
end ShapeReduction
