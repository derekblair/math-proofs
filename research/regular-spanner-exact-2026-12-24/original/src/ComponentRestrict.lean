import ComponentCost
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
noncomputable section
variable {n:ℕ}
def cg (A : Fin n→Fin n→Bool) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false) : SimpleGraph (Fin n) where
  Adj x y:=A x y=true
  symm := by constructor; intro x y h; simpa [hs x y] using h
  loopless := by constructor; intro x; simp [hl]
noncomputable def compToFin {G:SimpleGraph (Fin n)} (C:G.ConnectedComponent) :
    Fin (Fintype.card C.supp) ≃ C.supp := (Fintype.equivFin C.supp).symm
theorem comp_q_closed (A:Fin n→Fin n→Bool) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (Q:Fin n→Fin n→Prop) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (C:(cg A hs hl).ConnectedComponent) {x y:Fin n} (hx:x∈C.supp) (hxy:Q x y) :
    y∈C.supp := by
  rcases hcover x y hxy with h|h|⟨z,_,hxz,hzy⟩
  · rwa [←h]
  · exact C.mem_supp_of_adj_mem_supp hx h
  · exact C.mem_supp_of_adj_mem_supp (C.mem_supp_of_adj_mem_supp hx hxz) hzy
theorem comp_pos {G:SimpleGraph (Fin n)} (C:G.ConnectedComponent) :
    1≤Fintype.card C.supp := by
  obtain ⟨x,hx⟩:=C.nonempty_supp
  have : Nonempty C.supp:=⟨⟨x,hx⟩⟩
  exact Fintype.card_pos
theorem comp_connected (A:Fin n→Fin n→Bool) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (C:(cg A hs hl).ConnectedComponent) :
    ∀ x y:Fin (Fintype.card C.supp),
      Relation.ReflTransGen (fun x y=>edgeLabel x y∈edgeSet (fun x y=>A ((compToFin C x).val) ((compToFin C y).val))) x y := by
  let f:=compToFin C
  let B:=fun x y=>A (f x).val (f y).val
  have hBsym:∀ x y,B x y=B y x:=fun x y=>hs _ _
  have hBloop:∀ x,B x x=false:=fun x=>hl _
  intro x y
  have hR: C.toSimpleGraph.Reachable (f x) (f y):=C.connected_toSimpleGraph.preconnected _ _
  have hpath:Relation.ReflTransGen C.toSimpleGraph.Adj (f x) (f y):=(SimpleGraph.reachable_iff_reflTransGen _ _).mp hR
  have hmap: C.toSimpleGraph.Adj ≤ Function.onFun (fun a b=>edgeLabel a b∈edgeSet B) f.symm := by
    intro a b hab
    change edgeLabel (f.symm a) (f.symm b)∈edgeSet B
    rw [edgeLabel_mem hBsym hBloop]
    change A a.val b.val=true at hab
    simpa [B] using hab
  have hh:=Relation.ReflTransGen.lift f.symm hmap (f x) (f y) hpath
  simpa [Function.onFun,f,B] using hh
theorem comp_degree (A:Fin n→Fin n→Bool) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (Q:Fin n→Fin n→Prop) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (C:(cg A hs hl).ConnectedComponent) (x:Fin (Fintype.card C.supp)) :
    (univ.filter (fun y=>Q (compToFin C x).val (compToFin C y).val)).card=
      (univ.filter (Q (compToFin C x).val)).card := by
  let f:=compToFin C
  apply Finset.card_bij (fun y _=>(f y).val)
  · intro y hy
    simpa using hy
  · intro a _ b _ hab
    exact f.injective (Subtype.ext hab)
  · intro y hy
    have hxy:Q (f x).val y:=(mem_filter.mp hy).2
    have hyC:=comp_q_closed A hs hl Q hcover C (f x).property hxy
    let b:C.supp:=⟨y,hyC⟩
    refine ⟨f.symm b,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · change Q (f x).val (f (f.symm b)).val
      simpa [b] using hxy
    · simp [b]
theorem comp_cover (A:Fin n→Fin n→Bool) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (Q:Fin n→Fin n→Prop) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (C:(cg A hs hl).ConnectedComponent) (x y:Fin (Fintype.card C.supp))
    (hxy:Q (compToFin C x).val (compToFin C y).val) :
    stripNear (fun a b=>A (compToFin C a).val (compToFin C b).val) univ x y := by
  let f:=compToFin C
  rcases hcover _ _ hxy with h|h|⟨z,_,hxz,hzy⟩
  · exact Or.inl (f.injective (Subtype.ext h))
  · exact Or.inr (Or.inl h)
  · have hz:C.supp z:=C.mem_supp_of_adj_mem_supp (f x).property hxz
    let v:C.supp:=⟨z,hz⟩
    refine Or.inr (Or.inr ⟨f.symm v,mem_univ _,?_,?_⟩)
    · change A (f x).val (f (f.symm v)).val=true
      simpa [v] using hxz
    · change A (f (f.symm v)).val (f y).val=true
      simpa [v] using hzy
theorem comp_sum {G:SimpleGraph (Fin n)} (g:Fin n→ℕ) :
    (∑ C:G.ConnectedComponent, ∑ x:Fin (Fintype.card C.supp),g (compToFin C x).val)=∑ x,g x := by
  let E:=Equiv.sigmaFiberEquiv G.connectedComponentMk
  have he:=Fintype.sum_equiv E (fun x=>g x.2.val) g (fun _=>rfl)
  rw [Fintype.sum_sigma] at he
  rw [←he]
  apply sum_congr rfl
  intro C _
  apply Finset.sum_bij (fun x _=>(compToFin C x : {x // G.connectedComponentMk x=C}))
  · intro x _
    exact @Finset.mem_univ {x // G.connectedComponentMk x=C} (@Subtype.fintype (Fin n) (fun x=>G.connectedComponentMk x=C) (fun a=>Classical.propDecidable (G.connectedComponentMk a=C)) (Fin.fintype n)) _
  · intro x _ y _ h
    exact (compToFin C).injective h
  · intro y _
    exact ⟨(compToFin C).symm y,mem_univ _,(compToFin C).apply_symm_apply y⟩
  · intro x _
    rfl
theorem comp_card_sum {G:SimpleGraph (Fin n)} :
    (∑ C:G.ConnectedComponent,Fintype.card C.supp)=n := by
  have h:=comp_sum (G:=G) (fun _=>1)
  simpa using h
theorem comp_edge_sum (A:Fin n→Fin n→Bool) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false) :
    (∑ C:(cg A hs hl).ConnectedComponent,
      (edgeSet (fun x y=>A (compToFin C x).val (compToFin C y).val)).card)=(edgeSet A).card := by
  let B:=fun (C:(cg A hs hl).ConnectedComponent) (x y:Fin (Fintype.card C.supp))=>
    A (compToFin C x).val (compToFin C y).val
  have hdeg : ∀ C x, GraphClassRows.d (B C) x=GraphClassRows.d A (compToFin C x).val := by
    intro C x
    rw [←nbr_card,←nbr_card]
    apply Finset.card_bij (fun y _=>(compToFin C y).val)
    · intro y hy
      simpa [nbr,B] using hy
    · intro a _ b _ hab
      exact (compToFin C).injective (Subtype.ext hab)
    · intro y hy
      have hxy:A (compToFin C x).val y=true:=by simpa [nbr] using hy
      have hyC:=C.mem_supp_of_adj_mem_supp (compToFin C x).property hxy
      let b:C.supp:=⟨y,hyC⟩
      refine ⟨(compToFin C).symm b,?_,?_⟩
      · simp [nbr,B,b,hxy]
      · simp [b]
  have hpart:=comp_sum (G:=cg A hs hl) (GraphClassRows.d A)
  have hlocal : ∀ C, (∑ x, GraphClassRows.d A (compToFin C x).val)=2*(edgeSet (B C)).card := by
    intro C
    simp_rw [←hdeg C]
    exact degreeSumEdges (B C) (fun x y=>hs _ _) (fun x=>hl _)
  have hglobal:=degreeSumEdges A hs hl
  simp_rw [hlocal] at hpart
  rw [←Finset.mul_sum,hglobal] at hpart
  change (∑ C, (edgeSet (B C)).card)=(edgeSet A).card
  omega
#print axioms comp_card_sum
#print axioms comp_edge_sum
#print axioms comp_degree
#print axioms comp_cover
#print axioms comp_sum
#print axioms comp_q_closed
#print axioms comp_pos
#print axioms comp_connected
end
end ShapeReduction
