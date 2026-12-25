import SixBinding
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
noncomputable section
variable {n:ℕ}
theorem six_no_graph_size (henum:∀ Q∈allReg6,∀ A∈Q.powersetCard 6,¬covers6 A Q)
    (hn:n=6) (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=3)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (he:(edgeSet A).card=6) : False := by
  subst n
  exact six_no_graph_of_enum henum A Q hs hl hAQ hQsym hQdeg hQloop hcover he
theorem graph_cubic_nonzero_lower_of_enum (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (henum:∀ Q∈allReg6,∀ A∈Q.powersetCard 6,¬covers6 A Q) (hk:k=3) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k) (hQloop:∀ x,¬Q x x)
    (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hres:n%(k+1)≠0) :
    n+2≤(edgeSet A).card+n/(k+1) := by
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
  have hlarge : ∀ C,r C≠0→2≤w C := by
    intro C hCr
    have hclarge : k+1<c C := by
      have hmin:=hcmin C
      by_contra! h
      have hEq:c C=k+1:=by omega
      exact hCr (by simp [r,hEq])
    have hE : c C≤e C := (core_degree_excess (B C) (P C) (by omega) hclarge
      (fun x y=>hs _ _) (fun x=>hl _) (fun _ _ h=>hAQ _ _ h)
      (fun _ _=>hQsym _ _) (hQd C) (fun _=>hQloop _)
      (comp_cover A hs hl Q hcover C) (comp_connected A hs hl C)).1
    have hT:=ht C
    change 2≤e C+t C-c C
    by_contra! hw1
    have ht1:t C=1:=by omega
    have heq:e C=c C:=by omega
    have hpar:=Q_regular_parity (P C) (fun _ _=>hQsym _ _) (fun _=>hQloop _) (hQd C)
    have hcEq:=hc C
    have hrlim:r C≤k:=by
      have h:=Nat.mod_lt (c C) (by omega : 0<k+1)
      change c C%(k+1)≤k
      omega
    have hsize:c C=6:=by
      rw [hk,ht1] at hcEq
      rw [hk] at hpar
      omega
    exact six_no_graph_size henum hsize (B C) (P C)
      (fun x y=>hs _ _) (fun x=>hl _) (fun _ _ h=>hAQ _ _ h)
      (fun _ _=>hQsym _ _) (by simpa [hk] using hQd C) (fun _=>hQloop _)
      (comp_cover A hs hl Q hcover C) (by change e C=6; omega)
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
  have hcost : 2≤∑ C:I,w C:=hcst.trans hsingle
  calc
    n+2≤n+(∑ C:I,w C):=Nat.add_le_add_left hcost _
    _≤n+(∑ C:I,r C)/(k+1)+(∑ C:I,w C):=Nat.add_le_add_right (Nat.le_add_right n _) _
    _=(edgeSet A).card+n/(k+1):=hidentity.symm
theorem cubic_nonzero_exact_of_enum
    (henum:∀ Q∈allReg6,∀ A∈Q.powersetCard 6,¬covers6 A Q)
    (hn:4≤n) (hr:n%4=2) :
    GoodSeed 3 n (n-n/4+2) ∧ ∀ e,GoodSeed 3 n e→n-n/4+2≤e := by
  let q:=n/4
  have hq:1≤q:=by dsimp [q]; omega
  have h1:4*q+2=n:=by dsimp [q]; omega
  have hext:=goodSeed_extend (q-1) prism_seed
  have hn':(q-1)*(3+1)+6=n:=by omega
  have he':(q-1)*3+7=n-q+2:=by omega
  constructor
  · rw [hn',he'] at hext
    exact hext
  · intro e he
    obtain ⟨A,Q,hs,hl,hqs,hql,hqd,haq,hcov,hee⟩:=he
    have h:=graph_cubic_nonzero_lower_of_enum A Q henum (rfl:3=3) hs hl haq hqs hqd hql hcov (by omega : n%(3+1)≠0)
    rw [hee] at h
    change n+2≤e+q at h
    change n-q+2≤e
    omega
#print axioms cubic_nonzero_exact_of_enum
#print axioms graph_cubic_nonzero_lower_of_enum
end
end ShapeReduction
