import ComponentRestrict
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
noncomputable section
variable {n:ℕ}
theorem graph_cheap_component_unique (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hk:5≤k) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k) (hQloop:∀ x,¬Q x x)
    (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hres:n%(k+1)≠0) (hcheap:(edgeSet A).card+n/(k+1)<n+k) :
    let c:=fun C:(cg A hs hl).ConnectedComponent=>Fintype.card C.supp
    let r:=fun C=>c C%(k+1)
    let t:=fun C=>c C/(k+1)
    let e:=fun C=>(edgeSet (fun x y=>A (compToFin C x).val (compToFin C y).val)).card
    let w:=fun C=>e C+t C-c C
    ∃ C, r C=n%(k+1) ∧ (∀ D,D≠C→ r D=0) ∧
       (edgeSet A).card+n/(k+1)=n+(∑ D,w D) := by
  dsimp only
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
  have hr : ∀ C,r C≤k := by
    intro C
    have h:=Nat.mod_lt (c C) (by omega : 0<k+1)
    change c C%(k+1)≤k
    omega
  have he : ∀ C,c C-1≤e C := fun C=>connected_edges_lower (hpos C) (comp_connected A hs hl C)
  have hw : ∀ C,w C+c C=e C+t C := by
    intro C
    have h1:=he C
    have h2:=ht C
    change e C+t C-c C+c C=e C+t C
    omega
  have hlarge : ∀ C,r C≠0→k≤2*w C := by
    intro C hCr
    have hr1:1≤r C:=by omega
    have hnc : c C=t C*(k+1)+r C:=by rw [mul_comm]; exact hc C
    have h:=connected_nonzero_residue_cost (B C) (P C) hk (ht C) hr1 (hr C) hnc
      (fun x y=>hs _ _) (fun x=>hl _) (fun _ _ h=>hAQ _ _ h)
      (fun _ _=>hQsym _ _) (hQd C) (fun _=>hQloop _)
      (comp_cover A hs hl Q hcover C) (comp_connected A hs hl C)
    change c C≤e C ∧ 2*(t C+(e C-c C))≥k at h
    change k≤2*(e C+t C-c C)
    omega
  have hn : n=∑ C:I,c C := (comp_card_sum (G:=G)).symm
  have hed : (edgeSet A).card=∑ C:I,e C := (comp_edge_sum A hs hl).symm
  exact cheap_component_unique k n (edgeSet A).card c t r w e hn hed hc hr hw hlarge hres hcheap
theorem graph_cost_lower_from_residue (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k E:ℕ}
    (hk:5≤k) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k) (hQloop:∀ x,¬Q x x)
    (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hres:n%(k+1)≠0) (hE:E≤k)
    (hbound:∀ C:(cg A hs hl).ConnectedComponent,
      Fintype.card C.supp%(k+1)=n%(k+1) →
      E≤(edgeSet (fun x y=>A (compToFin C x).val (compToFin C y).val)).card+
        Fintype.card C.supp/(k+1)-Fintype.card C.supp) :
    n+E≤(edgeSet A).card+n/(k+1) := by
  by_contra! hcheap
  have h:=graph_cheap_component_unique A Q hk hs hl hAQ hQsym hQdeg hQloop hcover hres (by omega)
  dsimp only at h
  obtain ⟨C,hC,_,hcost⟩:=h
  have hb:=hbound C hC
  have hsum:=Finset.single_le_sum (f:=fun D:(cg A hs hl).ConnectedComponent=>
    (edgeSet (fun x y=>A (compToFin D x).val (compToFin D y).val)).card+
    Fintype.card D.supp/(k+1)-Fintype.card D.supp)
    (fun j _=>Nat.zero_le _) (mem_univ C)
  omega
theorem graph_nonnegative_cost (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k) (hQloop:∀ x,¬Q x x)
    (hcover:∀ x y,Q x y→stripNear A univ x y) :
    n≤(edgeSet A).card+n/(k+1) := by
  let G:=cg A hs hl
  let I:=G.ConnectedComponent
  let c:=fun C:I=>Fintype.card C.supp
  let B:=fun (C:I) (x y:Fin (c C))=>A (compToFin C x).val (compToFin C y).val
  let P:=fun (C:I) (x y:Fin (c C))=>Q (compToFin C x).val (compToFin C y).val
  let e:=fun C:I=>(edgeSet (B C)).card
  have hQd : ∀ C (x:Fin (c C)), (univ.filter (P C x)).card=k := by
    intro C x
    exact (comp_degree A hs hl Q hcover C x).trans (hQdeg _)
  have hcmin : ∀ C,k+1≤c C := by
    intro C
    let x:Fin (c C):=⟨0,by have :=comp_pos C; exact this⟩
    have hnot:x∉univ.filter (P C x):=by simp [P,hQloop]
    have h:=card_le_card (subset_univ (insert x (univ.filter (P C x))))
    rw [card_insert_of_notMem hnot,hQd,card_univ,Fintype.card_fin] at h
    omega
  have hc := Finset.sum_le_sum (s:=univ) (fun (C:I) _=>hcmin C)
  have he : ∀ C,c C≤e C+1 := by
    intro C
    have h:=connected_edges_lower (comp_pos C) (comp_connected A hs hl C)
    change c C-1≤e C at h
    omega
  have hh:= Finset.sum_le_sum (s:=univ) (fun (C:I) _=>he C)
  have hn : (∑ C:I,c C)=n := comp_card_sum (G:=G)
  have heq : (∑ C:I,e C)=(edgeSet A).card := comp_edge_sum A hs hl
  rw [hn] at hc hh
  rw [Finset.sum_add_distrib,heq] at hh
  simp only [Finset.sum_const,card_univ,nsmul_eq_mul,mul_one] at hc hh
  have hq:Fintype.card I≤n/(k+1):=(Nat.le_div_iff_mul_le (by omega : 0<k+1)).2 hc
  exact hh.trans (Nat.add_le_add_left hq _)
#print axioms graph_nonnegative_cost
#print axioms graph_cheap_component_unique
#print axioms graph_cost_lower_from_residue
end
end ShapeReduction
