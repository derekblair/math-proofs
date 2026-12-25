import ComponentReplace
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
noncomputable section
variable {n:ℕ}
theorem graph_nonzero_residue_lower (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hk:2≤k) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k) (hQloop:∀ x,¬Q x x)
    (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hres:n%(k+1)≠0) :
    n+1≤(edgeSet A).card+n/(k+1) := by
  let G:=cg A hs hl
  let I:=G.ConnectedComponent
  let c:=fun C:I=>Fintype.card C.supp
  let r:=fun C:I=>c C%(k+1)
  let t:=fun C:I=>c C/(k+1)
  let B:=fun (C:I) (x y:Fin (c C))=>A (compToFin C x).val (compToFin C y).val
  let P:=fun (C:I) (x y:Fin (c C))=>Q (compToFin C x).val (compToFin C y).val
  let e:=fun C:I=>(edgeSet (B C)).card
  let w:=fun C:I=>e C+t C-c C
  have hpos : ∀ C,1≤c C := fun C=>comp_pos C
  have hQd : ∀ C (x:Fin (c C)), (univ.filter (P C x)).card=k := by
    intro C x
    exact (comp_degree A hs hl Q hcover C x).trans (hQdeg _)
  have hcmin : ∀ C,k+1≤c C := by
    intro C
    let x:Fin (c C):=⟨0,by have :=hpos C; omega⟩
    have hnot:x∉univ.filter (P C x):=by simp [P,hQloop]
    have h:=card_le_card (subset_univ (insert x (univ.filter (P C x))))
    rw [card_insert_of_notMem hnot,hQd,card_univ,Fintype.card_fin] at h
    omega
  have ht : ∀ C,1≤t C := by
    intro C
    exact (Nat.le_div_iff_mul_le (by omega : 0<k+1)).2 (by simpa using hcmin C)
  have hc : ∀ C,c C=(k+1)*t C+r C := fun C=>(Nat.div_add_mod (c C) (k+1)).symm
  have he : ∀ C,c C-1≤e C := fun C=>connected_edges_lower (hpos C) (comp_connected A hs hl C)
  have hw : ∀ C,w C+c C=e C+t C := by
    intro C
    have h1:=he C
    have h2:=ht C
    change e C+t C-c C+c C=e C+t C
    omega
  have hlarge : ∀ C,r C≠0→1≤w C := by
    intro C hCr
    have hclarge : k+1<c C := by
      have hmin:=hcmin C
      by_contra! h
      have hEq:c C=k+1:=by omega
      exact hCr (by simp [r,hEq])
    have hE : c C≤e C := (core_degree_excess (B C) (P C) hk hclarge
      (fun x y=>hs _ _) (fun x=>hl _) (fun _ _ h=>hAQ _ _ h)
      (fun _ _=>hQsym _ _) (hQd C) (fun _=>hQloop _)
      (comp_cover A hs hl Q hcover C) (comp_connected A hs hl C)).1
    have hT:=ht C
    change 1≤e C+t C-c C
    omega
  have hn : n=∑ C:I,c C := (comp_card_sum (G:=G)).symm
  have hed : (edgeSet A).card=∑ C:I,e C := (comp_edge_sum A hs hl).symm
  have hidentity:=component_cost_identity k n (edgeSet A).card c t r w e hn hed hc hw
  have hsum : n=(k+1)*(∑ C:I,t C)+(∑ C:I,r C) := by
    calc
      n=∑ C:I,c C:=hn
      _=(k+1)*(∑ C:I,t C)+(∑ C:I,r C):=by
        simp_rw [hc]
        rw [Finset.sum_add_distrib,Finset.mul_sum]
  have hsome : ∃ C:I,r C≠0 := by
    by_contra! h
    have hz:(∑ C:I,r C)=0:=Finset.sum_eq_zero (fun C _=>h C)
    rw [hsum,Nat.mul_add_mod,hz,Nat.zero_mod] at hres
    exact hres rfl
  obtain ⟨C,hC⟩:=hsome
  have hsingle:=Finset.single_le_sum (f:=w) (fun j _=>Nat.zero_le _) (mem_univ C)
  have hcst:=hlarge C hC
  have hcost : 1≤∑ C:I,w C:=hcst.trans hsingle
  calc
    n+1≤n+(∑ C:I,w C):=Nat.add_le_add_left hcost _
    _≤n+(∑ C:I,r C)/(k+1)+(∑ C:I,w C):=Nat.add_le_add_right (Nat.le_add_right n _) _
    _=(edgeSet A).card+n/(k+1):=hidentity.symm
#print axioms graph_nonzero_residue_lower
end
end ShapeReduction
