import AnchorRestCount
open Finset Classical GraphClassRows WindowStructure SeedTwoHub
namespace ShapeReduction
variable {n:ℕ}
theorem anchor_template_budget (A:Fin n→Fin n→Bool) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
 (v a b:Fin n) (hab:a≠b) (hnab:¬(cg A hs hl).Adj a b)
 (hv:(cg A hs hl).neighborFinset v={a,b}) :
 ∃ e:Fin n≃Fin n, ∃ E:Finset (Fin n×Fin n),
 E.card+n+(common (cg A hs hl) a b).card=(edgeSet A).card+(residual (cg A hs hl) a b).card+2 ∧ E⊆anchorRestEdges n ∧ relabelAdj A e=anchorA (wing (cg A hs hl) a b).card (wing (cg A hs hl) b a).card (residual (cg A hs hl) a b).card E := by
  classical
  let G:=cg A hs hl
  let α:=(wing G a b).card
  let β:=(wing G b a).card
  let r:=(residual G a b).card
  obtain ⟨e,he⟩:=anchor_relabel_exists G v a b hab hv
  let B:=relabelAdj A e
  let E:=(edgeSet B).filter (fun p=>3≤p.1.val)
  have hE:E⊆anchorRestEdges n:=by
    intro p hp
    have h:=mem_filter.mp hp
    have hlt: p.1<p.2:=(mem_filter.mp h.1).2.1
    exact mem_filter.mpr ⟨mem_univ _,h.2,hlt⟩
  have ds (x:Fin n):=standardAnchorTag_decode α β r x
  have da (x:Fin n):=anchorTag_decode G v a b (e x) hab hv
  have dec0 (x:Fin n):e x=v↔x.val=0:=by rw [←(da x).1,he]; exact (ds x).1
  have dec1 (x:Fin n):e x=a↔x.val=1:=by rw [←(da x).2.1,he]; exact (ds x).2.1
  have dec2 (x:Fin n):e x=b↔x.val=2:=by rw [←(da x).2.2.1,he]; exact (ds x).2.2.1
  refine ⟨e,E,anchor_rest_count A hs hl v a b hab hnab hv e dec0 dec1 dec2,hE,?_⟩
  have hsym:∀ x y,B x y=B y x:=fun x y=>hs _ _
  have hloop:∀ x,B x x=false:=fun x=>hl _
  have hTs:∀ x y,anchorA α β r E x y=anchorA α β r E y x:=by
    intro x y
    simp only [anchorA,min_comm x.val y.val,max_comm x.val y.val]
    have h:edgeLabel x y=edgeLabel y x:=by simp [edgeLabel,min_comm,max_comm]
    rw [h]
  have hforward:∀ x y:Fin n,x<y→B x y=anchorA α β r E x y:=by
    intro x y hxy
    have hlt:x.val<y.val:=hxy
    have hrest: x.val≥3→(edgeLabel x y∈E↔B x y=true):=by
      intro h3
      simp only [E,mem_filter,edgeLabel,min_eq_left hxy.le,max_eq_right hxy.le]
      have hM: (x,y)∈edgeSet B ↔ B x y=true:=by
        simpa [edgeLabel,min_eq_left hxy.le,max_eq_right hxy.le] using edgeLabel_mem hsym hloop x y
      rw [hM]
      simp [h3]
    have htest:B x y=true↔anchorA α β r E x y=true:=by
      simp only [anchorA,min_eq_left hlt.le,max_eq_right hlt.le,decide_eq_true_eq,true_and,hlt]
      by_cases h0:x.val=0
      · have hx: e x=v:=(dec0 x).2 h0
        have hh:B x y=true↔e y=a∨e y=b:=by
          change G.Adj (e x) (e y)↔_
          rw [hx,←G.mem_neighborFinset, hv]
          simp
        rw [hh,dec1,dec2]
        omega
      by_cases h1:x.val=1
      · have hx:e x=a:=(dec1 x).2 h1
        by_cases hy:y.val=2
        · have hb:e y=b:=(dec2 y).2 hy
          have hh:B x y≠true:=by
            intro h
            change G.Adj (e x) (e y) at h
            rw [hx,hb] at h
            exact hnab h
          simp [h1,hy] at *
          exact hh
        have h3:3≤y.val:=by omega
        have hY:=anchorTag_hubs G v a b (e y) hab hv (fun h=>by have := (dec0 y).1 h; omega) (fun h=>by have := (dec1 y).1 h; omega) (fun h=>by have := (dec2 y).1 h; omega)
        have hh:B x y=true↔anchorTag G v a b (e y)=3∨anchorTag G v a b (e y)=6:=by
          change G.Adj (e x) (e y)↔_
          rw [hx]; exact hY.1
        rw [hh,he,(ds y).2.2.2.1,(ds y).2.2.2.2.2.2]
        omega
      by_cases h2:x.val=2
      · have hx:e x=b:=(dec2 x).2 h2
        have hY:=anchorTag_hubs G v a b (e y) hab hv (fun h=>by have := (dec0 y).1 h; omega) (fun h=>by have := (dec1 y).1 h; omega) (fun h=>by have := (dec2 y).1 h; omega)
        have hh:B x y=true↔anchorTag G v a b (e y)=4∨anchorTag G v a b (e y)=6:=by
          change G.Adj (e x) (e y)↔_
          rw [hx]; exact hY.2
        rw [hh,he,(ds y).2.2.2.2.1,(ds y).2.2.2.2.2.2]
        omega
      have h3:3≤x.val:=by omega
      rw [←hrest h3]
      simp [h0,h1,h2,h3]
    cases hB:B x y <;> cases hT:anchorA α β r E x y <;> simp_all
  funext x y
  rcases lt_trichotomy x y with h|rfl|h
  · exact hforward x y h
  · simp [relabelAdj,hl,anchorA]
  · change B x y=anchorA α β r E x y
    rw [hsym x y,hTs x y]
    exact hforward y x h
#print axioms anchor_template_budget
end ShapeReduction
