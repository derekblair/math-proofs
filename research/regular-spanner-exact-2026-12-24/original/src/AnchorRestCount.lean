import AnchorTemplate
open Finset Classical GraphClassRows WindowStructure SeedTwoHub
namespace ShapeReduction
variable {n:ℕ}
theorem anchor_rest_count (A:Fin n→Fin n→Bool) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
 (v a b:Fin n) (hab:a≠b) (hnab:¬(cg A hs hl).Adj a b)
 (hv:(cg A hs hl).neighborFinset v={a,b}) (e:Fin n≃Fin n)
 (d0:∀ x,e x=v↔x.val=0) (d1:∀ x,e x=a↔x.val=1) (d2:∀ x,e x=b↔x.val=2) :
 ((edgeSet (relabelAdj A e)).filter (fun p=>3≤p.1.val)).card+ n+(common (cg A hs hl) a b).card =
 (edgeSet A).card+(residual (cg A hs hl) a b).card+2 := by
  classical
  let G:=cg A hs hl
  let H:=(G.deleteIncidenceSet a).deleteIncidenceSet b
  let B:=relabelAdj A e
  let E:=(edgeSet B).filter (fun p=>3≤p.1.val)
  have hmem (x y:Fin n): (x,y)∈E ↔ x<y ∧ B x y=true ∧ 3≤x.val:=by
    simp [E,edgeSet,and_assoc]
  have hf (x y:Fin n):H.Adj (e x) (e y)↔B x y=true ∧ 3≤x.val ∧ 3≤y.val:=by
    simp only [H,SimpleGraph.deleteIncidenceSet_adj, show G.Adj (e x) (e y) ↔ B x y=true from Iff.rfl]
    constructor
    · rintro ⟨⟨h,h1,h2⟩,h3,h4⟩
      have hx:x.val≠0:=by
        intro hz
        have hxv: e x=v:=(d0 x).2 hz
        have hh:G.Adj v (e y):=by change G.Adj (e x) (e y) at h; simpa only [hxv] using h
        have hy: e y ∈ G.neighborFinset v:=(G.mem_neighborFinset _ _).2 hh
        rw [hv,mem_insert,mem_singleton] at hy
        rcases hy with hy|hy
        · exact h2 hy
        · exact h4 hy
      have hy:y.val≠0:=by
        intro hz
        have hyv:e y=v:=(d0 y).2 hz
        have hh:G.Adj v (e x):=by change G.Adj (e x) (e y) at h; simpa only [hyv] using h.symm
        have hx':e x∈G.neighborFinset v:=(G.mem_neighborFinset _ _).2 hh
        rw [hv,mem_insert,mem_singleton] at hx'
        rcases hx' with hx'|hx'
        · exact h1 hx'
        · exact h3 hx'
      have h1':x.val≠1:=fun h=>h1 ((d1 x).2 h)
      have h2':y.val≠1:=fun h=>h2 ((d1 y).2 h)
      have h3':x.val≠2:=fun h=>h3 ((d2 x).2 h)
      have h4':y.val≠2:=fun h=>h4 ((d2 y).2 h)
      exact ⟨h,by omega,by omega⟩
    · rintro ⟨h,hx,hy⟩
      exact ⟨⟨h,fun h=>by have :=(d1 x).1 h; omega,fun h=>by have :=(d1 y).1 h; omega⟩,fun h=>by have :=(d2 x).1 h; omega,fun h=>by have :=(d2 y).1 h; omega⟩
  have hc:E.card=H.edgeFinset.card:=by
    apply card_bij (fun p _=>s(e p.1,e p.2))
    · rintro ⟨x,y⟩ hp
      obtain ⟨hlt,hB,h3⟩:=(hmem x y).1 hp
      exact SimpleGraph.mem_edgeFinset.mpr ((hf x y).2 ⟨hB,h3,by have h:x.val<y.val:=hlt; omega⟩)
    · rintro ⟨x,y⟩ hxy ⟨z,w⟩ hzw h
      have h1:=(hmem x y).1 hxy
      have h2:=(hmem z w).1 hzw
      rcases Sym2.eq_iff.mp h with ⟨hx,hy⟩|⟨hx,hy⟩
      · exact Prod.ext (e.injective hx) (e.injective hy)
      · have hx:x=w:=e.injective hx
        have hy:y=z:=e.injective hy
        have hz:y<x:=by rw [hy,hx]; exact h2.1
        exact (lt_asymm h1.1 hz).elim
    · intro z hz
      induction z using Sym2.inductionOn with
      | _ p q =>
        let x:=e.symm p
        let y:=e.symm q
        have hq:H.Adj (e x) (e y):=by simpa [x,y] using (SimpleGraph.mem_edgeFinset.mp hz)
        obtain ⟨hB,hx,hy⟩:=(hf x y).1 hq
        rcases lt_trichotomy x y with h|h|h
        · exact ⟨(x,y),(hmem _ _).2 ⟨h,hB,hx⟩,by simp [x,y]⟩
        · have hc:B x x=true:=by simpa only [←h] using hB
          simp [B,relabelAdj,hl] at hc
        · exact ⟨(y,x),(hmem _ _).2 ⟨h,by simpa only [B,relabelAdj,hs (e x) (e y)] using hB,hy⟩,by simp [x,y,Sym2.eq_swap]⟩
  have hh:=twoHubEdgeIdentity G a b hab
  have hab0:hubEdge G a b=0:=by
    unfold hubEdge
    exact ite_eq_right hnab
  change G.edgeFinset.card+(residual G a b).card+2=H.edgeFinset.card+Fintype.card (Fin n)+(common G a b).card+hubEdge G a b at hh
  rw [Fintype.card_fin,hab0,add_zero] at hh
  have hg:G.edgeFinset.card=(edgeSet A).card:=cg_edge_card_eq A hs hl
  change E.card+n+(common G a b).card=(edgeSet A).card+(residual G a b).card+2
  omega
#print axioms anchor_rest_count
end ShapeReduction
