import WindowSharpSplit
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem actual_window_sharp_or_disjoint (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k r:ℕ}
    (hk:5≤k) (hr:3≤r) (hrk:k-4≤r) (hn:n=k+1+r)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b)
    (hdeg:∀ x,GraphClassRows.d A x<k) :
    2*k-6≤2*((edgeSet A).card-n) ∨
      ∃ x y,GraphClassRows.d A x=2 ∧ GraphClassRows.d A y=2 ∧ Disjoint (nbr A x) (nbr A y) := by
  have hS:supportSet A=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro s h
    have he:GraphClassRows.d A s=k:=(support_saturation A Q hs hl hAQ hQdeg hQloop hcover h).2
    exact (Nat.ne_of_lt (hdeg s)) he
  have hL:leafSet A=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro l hl'
    obtain ⟨y,hy⟩:=leaf_unique A hl'
    have hh:y∈supportSet A:=mem_filter.mpr ⟨mem_univ _,l,hl',(hy y).mpr rfl⟩
    simp [hS] at hh
  have hC:coreSet A=univ:=by simp [coreSet,hL]
  let h:=fun x:Fin n=>GraphClassRows.d A x-2
  have hmin:∀ x,2≤GraphClassRows.d A x:=by
    intro x
    have hh:=core_minimum_degree A Q (by omega :2≤k) (by omega :k+1<n)
      hs hl hAQ hQsym hQdeg hQloop hcover hconn x (by rw [hC]; simp)
    simpa [hC,nbr_card] using hh
  have hT:2*((edgeSet A).card-n)=∑ x,h x:=by
    have hh:=(core_degree_excess A Q (by omega :2≤k) (by omega :k+1<n)
        hs hl hAQ hQsym hQdeg hQloop hcover hconn).2
    simpa [hC,h,nbr_card] using hh
  have hhcap:∀ x,h x+2≤k:=by
    intro x
    have hd:=hdeg x
    have hm:=hmin x
    dsimp [h]
    omega
  have hUdeg:∀ x:Fin n,(nbr A x∩univ).card=h x+2:=by
    intro x
    rw [inter_univ,nbr_card]
    have hm:=hmin x
    dsimp [h]
    omega
  have hdu:∀ v∈(univ:Finset (Fin n)),(nbr A v∩univ).card≤h v+1+indicator (v∈(univ:Finset (Fin n))):=by
    intro v hv
    have hh:=hUdeg v
    simp [indicator] at *
    omega
  have hsplit:=window_sharp_or_disjoint_pairs A Q univ univ h hk rfl (subset_univ _) (by simpa using hn)
    hT hr hrk (by omega :2*((edgeSet A).card-n)%2=0)
    hs hl hQloop hQdeg (fun _ _ _ _=>mem_univ _) (fun x _ y hxy=>hcover x y hxy)
    hdu (fun x _=>hUdeg x) (fun x _=>hhcap x)
  rcases hsplit with hb|⟨x,_,y,_,hx,hy,hdis⟩
  · exact Or.inl hb
  · right
    have hx2:=hmin x
    have hy2:=hmin y
    dsimp [h] at hx hy
    exact ⟨x,y,by omega,by omega,by simpa using hdis⟩
#print axioms actual_window_sharp_or_disjoint
end ShapeReduction
