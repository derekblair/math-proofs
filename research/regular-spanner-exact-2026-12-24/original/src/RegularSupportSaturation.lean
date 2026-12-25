import ShapeBSupportFrame
open Finset Classical GraphClassRows
namespace WindowStructure
variable {n:ℕ}
theorem regular_leaf_support_saturated {A:Fin n→Fin n→Bool} {Q:Fin n→Fin n→Prop}
    {l s:Fin n} {k:ℕ}
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x)
    (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hleaf:∀ x,A l x=true↔x=s) :
    univ.filter (Q s)=nbr A s ∧
    univ.filter (Q l)=(insert s (nbr A s)).erase l := by
  have hls:A l s=true:=(hleaf s).mpr rfl
  have hsl:A s l=true:=by rw [hs]; exact hls
  have hne:l≠s:=by intro h; subst s; rw [hl] at hls; contradiction
  have hlN:l∈nbr A s:=by simp [nbr,hsl]
  have hsN:s∉nbr A s:=by simp [nbr,hl]
  let B:=(insert s (nbr A s)).erase l
  have hlB:l∈insert s (nbr A s):=mem_insert_of_mem hlN
  have hB:B.card=(nbr A s).card:=by
    dsimp [B]; rw [card_erase_of_mem hlB,card_insert_of_notMem hsN]; omega
  have hsub : univ.filter (Q l)⊆B := by
    intro u hu
    have hq:Q l u:=(mem_filter.mp hu).2
    have hn:u≠l := fun h=>hQloop l (h ▸ hq)
    apply mem_erase.mpr
    refine ⟨hn,?_⟩
    rcases hcover l u hq with he|he|⟨x,_,hx,hu⟩
    · exact (hn he.symm).elim
    · exact mem_insert.mpr (Or.inl ((hleaf u).mp he))
    · have hxS: x=s := (hleaf x).mp hx
      rw [hxS] at hu
      exact mem_insert_of_mem (by simp [nbr,hu])
  have hsub2 : nbr A s⊆univ.filter (Q s) := by
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _,hAQ s u (by simpa [nbr] using hu)⟩
  have hc1:=card_le_card hsub
  have hc2:=card_le_card hsub2
  rw [hQdeg,hB] at hc1
  rw [hQdeg] at hc2
  refine ⟨(eq_of_subset_of_card_le hsub2 (by rw [hQdeg]; exact hc1)).symm,?_⟩
  exact eq_of_subset_of_card_le hsub (by rw [hQdeg,hB]; exact hc2)
#print axioms regular_leaf_support_saturated
theorem regular_support_exterior {A:Fin n→Fin n→Bool} {Q:Fin n→Fin n→Prop}
    {W T:Finset (Fin n)} {s:Fin n} {k:ℕ}
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hQsym:∀ x y,Q x y↔Q y x)
    (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hT:T.Nonempty) (hWT:Disjoint W T) (hsW:s∉W)
    (hleaf:∀ l∈T,∀ x,A l x=true↔x=s) :
    (univ.filter (Q s)=nbr A s) ∧
    (∀ v∈W,∀ x∈insert s T,Q v x↔A v s=true) := by
  obtain ⟨l,hlT⟩:=hT
  have hsat:=regular_leaf_support_saturated hs hl hAQ hQdeg hQloop hcover (hleaf l hlT)
  refine ⟨hsat.1,?_⟩
  intro v hv x hx
  rcases mem_insert.mp hx with he|he
  · subst x
    rw [hQsym v s,hs v s]
    have he : (v∈univ.filter (Q s))↔v∈nbr A s := by rw [hsat.1]
    simpa [nbr] using he
  · have hsat' := regular_leaf_support_saturated hs hl hAQ hQdeg hQloop hcover (hleaf x he)
    have hvx:v≠x:=fun h=>Finset.disjoint_left.mp hWT hv (h.symm ▸ he)
    have hvs:v≠s:=fun h=>hsW (h ▸ hv)
    have heq : (v∈univ.filter (Q x))↔v∈(insert s (nbr A s)).erase x := by rw [hsat'.2]
    rw [hQsym v x,hs v s]
    simpa [mem_erase,mem_insert,hvx,hvs,nbr] using heq
#print axioms regular_support_exterior
theorem regular_support_partition {I:Type*} [DecidableEq I]
    (W:Finset (Fin n)) (sup:I→Fin n) (T:I→Finset (Fin n))
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hQsym:∀ x y,Q x y↔Q y x)
    (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hinj:Function.Injective sup)
    (hsW:∀ i,sup i∉W) (hWT:∀ i,Disjoint W (T i))
    (hT:∀ i,(T i).Nonempty)
    (hsind:∀ i j,A (sup i) (sup j)=false)
    (hleaf:∀ i,∀ l∈T i,∀ x,A l x=true↔x=sup i)
    (hpart:∀ x∉W,∃ i,x∈insert (sup i) (T i)) :
    let E:=fun i=>insert (sup i) (T i)
    (∀ i,E i⊆univ\W) ∧
    (∀ i j,i≠j→Disjoint (E i) (E j)) ∧
    (∀ i,(E i).card+(W.filter (fun v=>A v (sup i)=true)).card=k+1) ∧
    ∀ v∈W,∀ i,∀ x∈E i,Q v x↔A v (sup i)=true := by
  dsimp only
  let E:=fun i=>insert (sup i) (T i)
  have hsT:∀ i j,sup i∉T j := by
    intro i j h
    have hh:=(hleaf j (sup i) h (sup j)).mpr rfl
    rw [hsind i j] at hh
    contradiction
  have hTdis:∀ i j,i≠j→Disjoint (T i) (T j) := by
    intro i j hne
    apply Finset.disjoint_left.mpr
    intro x hi hj
    have h: A x (sup i)=true := (hleaf i x hi _).mpr rfl
    exact hne (hinj ((hleaf j x hj _).mp h))
  have hEW:∀ i,E i⊆univ\W := by
    intro i x hx
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hxW
    rcases mem_insert.mp hx with hx|hx
    · exact hsW i (hx ▸ hxW)
    · exact Finset.disjoint_left.mp (hWT i) hxW hx
  have hEdis:∀ i j,i≠j→Disjoint (E i) (E j) := by
    intro i j hne
    apply Finset.disjoint_left.mpr
    intro x hi hj
    rcases mem_insert.mp hi with hi|hi <;> rcases mem_insert.mp hj with hj|hj
    · exact hne (hinj (hi.symm.trans hj))
    · exact hsT i j (hi ▸ hj)
    · exact hsT j i (hj ▸ hi)
    · exact Finset.disjoint_left.mp (hTdis i j hne) hi hj
  have hsat:∀ i,univ.filter (Q (sup i))=nbr A (sup i) ∧
      (∀ v∈W,∀ x∈E i,Q v x↔A v (sup i)=true) := by
    intro i
    exact regular_support_exterior hs hl hAQ hQdeg hQloop hQsym hcover (hT i) (hWT i) (hsW i) (hleaf i)
  refine ⟨hEW,hEdis,?_,fun v hv i x hx=>(hsat i).2 v hv x hx⟩
  intro i
  have hN:nbr A (sup i)=T i∪W.filter (fun v=>A v (sup i)=true) := by
    ext x
    simp only [nbr,mem_filter,mem_univ,true_and,mem_union]
    constructor
    · intro h
      by_cases hx:x∈W
      · exact Or.inr ⟨hx,by rw [hs]; exact h⟩
      · obtain ⟨j,hj⟩:=hpart x hx
        rcases mem_insert.mp hj with rfl|hj
        · rw [hsind] at h; contradiction
        · have hij : i=j := hinj ((hleaf j x hj (sup i)).mp (by rw [hs]; exact h))
          subst j; exact Or.inl hj
    · rintro (h|⟨hx,h⟩)
      · rw [hs]; exact (hleaf i x h _).mpr rfl
      · rwa [hs]
  have hd:Disjoint (T i) (W.filter (fun v=>A v (sup i)=true)) :=
    (hWT i).symm.mono Subset.rfl (filter_subset _ _)
  have hcard:=hQdeg (sup i)
  rw [(hsat i).1,hN,card_union_of_disjoint hd] at hcard
  change (E i).card+(W.filter (fun v=>A v (sup i)=true)).card=k+1
  dsimp [E]
  rw [card_insert_of_notMem (hsT i i)]
  omega
#print axioms regular_support_partition
theorem shapeB_original_support_no {I:Type*} [DecidableEq I]
    (S D:Finset (Fin n)) (C:Finset I) (col:Fin n→I) (pair:Fin n→Finset I)
    (sup:I→Fin n) (T:I→Finset (Fin n))
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    {b:Fin n} {a c:I} {k p r:ℕ}
    (ha:a∈C) (hc:c∈C) (hac:a≠c)
    (hp:3≤p) (hr:p≤r) (hr':r≤2*p-3) (hk:k+2=4*p+r)
    (hb:b∉S∪D) (hSD:Disjoint S D) (hD:D.card=p)
    (hcol:∀ v∈S,col v∈C) (hpair:∀ z∈D,(pair z).card=2∧pair z⊆C)
    (hmain:{a,c}∈D.image pair)
    (hmax:∀ B∈D.image pair,(D.filter (fun v=>pair v=B)).card≤(D.filter (fun v=>pair v={a,c})).card)
    (hs:∀ v u,A v u=A u v) (hl:∀ v,A v v=false)
    (hAQ:∀ v u,A v u=true→Q v u)
    (hcover:∀ v u,Q v u→stripNear A univ v u)
    (hQsym:∀ v u,Q v u↔Q u v)
    (hQloop:∀ v,¬Q v v) (hQdeg:∀ v,(univ.filter (Q v)).card=k)
    (hinj:Function.Injective sup)
    (hsW:∀ i,sup i∉S∪D) (hWT:∀ i,Disjoint (S∪D) (T i))
    (hT:∀ i,(T i).Nonempty) (hsind:∀ i j,A (sup i) (sup j)=false)
    (hleaf:∀ i,∀ l∈T i,∀ x,A l x=true↔x=sup i)
    (hpart:∀ x∉S∪D,∃ i,x∈insert (sup i) (T i))
    (hsingle:∀ v∈S,∀ i,A v (sup i)=true↔col v=i)
    (hdouble:∀ z∈D,∀ i,A z (sup i)=true↔i∈pair z)
    (hdeg:∀ v∈S,∃ u∈S∪D,A v u=true)
    (he:(insideEdges A (S∪D)).card+2≤2*p+r+HubEndpointCheck.strip p (2*p+r)) : False := by
  let W:=S∪D
  let E:=fun i=>insert (sup i) (T i)
  have hExt:=regular_support_partition W sup T A Q hs hl hAQ hQdeg hQloop hQsym hcover hinj hsW hWT hT hsind hleaf hpart
  change (∀ i,E i⊆univ\W) ∧ (∀ i j,i≠j→Disjoint (E i) (E j)) ∧
    (∀ i,(E i).card+(W.filter (fun v=>A v (sup i)=true)).card=k+1) ∧
      ∀ v∈W,∀ i,∀ x∈E i,Q v x↔A v (sup i)=true at hExt
  obtain ⟨hE,hEdis,hsize,hQE⟩:=hExt
  have hsize' : ∀ i,(E i).card+((S.filter (fun v=>col v=i))∪(D.filter (fun z=>i∈pair z))).card=k+1 := by
    intro i
    have heq : W.filter (fun v=>A v (sup i)=true)=(S.filter (fun v=>col v=i))∪(D.filter (fun z=>i∈pair z)) := by
      ext v
      simp only [W,mem_filter,mem_union]
      constructor
      · rintro ⟨hv|hv,hA⟩
        · exact Or.inl ⟨hv,(hsingle v hv i).mp hA⟩
        · exact Or.inr ⟨hv,(hdouble v hv i).mp hA⟩
      · rintro (⟨hv,hc⟩|⟨hv,hc⟩)
        · exact ⟨Or.inl hv,(hsingle v hv i).mpr hc⟩
        · exact ⟨Or.inr hv,(hdouble v hv i).mpr hc⟩
    rw [←heq]; exact hsize i
  have hsExt : ∀ v∈S,(univ\W).filter (Q v)=E (col v) := by
    intro v hv
    have hvW:v∈W:=mem_union_left _ hv
    ext x
    constructor
    · intro hx
      obtain ⟨hxW,hq⟩:=mem_filter.mp hx
      obtain ⟨i,hi⟩:=hpart x (mem_sdiff.mp hxW).2
      have heq:col v=i := (hsingle v hv i).mp ((hQE v hvW i x hi).mp hq)
      rwa [heq]
    · intro hx
      exact mem_filter.mpr ⟨hE (col v) hx,(hQE v hvW (col v) x hx).mpr ((hsingle v hv _).mpr rfl)⟩
  have hdExt:∀ z∈D,∀ i l,i≠l→pair z={i,l}→(univ\W).filter (Q z)=E i∪E l := by
    intro z hz i l hil hpair'
    have hzW:z∈W:=mem_union_right _ hz
    ext x
    constructor
    · intro hx
      obtain ⟨hxW,hq⟩:=mem_filter.mp hx
      obtain ⟨i',hi'⟩:=hpart x (mem_sdiff.mp hxW).2
      have hm:i'∈pair z := (hdouble z hz i').mp ((hQE z hzW i' x hi').mp hq)
      rw [hpair'] at hm
      rcases mem_insert.mp hm with rfl|hm
      · exact mem_union_left _ hi'
      · have h':i'=l:=mem_singleton.mp hm
        subst i'; exact mem_union_right _ hi'
    · intro hx
      rcases mem_union.mp hx with hx|hx
      · exact mem_filter.mpr ⟨hE i hx,(hQE z hzW i x hx).mpr ((hdouble z hz i).mpr (by rw [hpair']; simp))⟩
      · exact mem_filter.mpr ⟨hE l hx,(hQE z hzW l x hx).mpr ((hdouble z hz l).mpr (by rw [hpair']; simp))⟩
  exact shapeB_regular_support_no S D C col pair E A Q ha hc hac hp hr hr' hk hb hSD hD hcol hpair hmain hmax hs hl hAQ
    (fun v _ u _=>hcover v u) (fun v _ u _=>hQsym v u) (fun v _=>hQloop v)
    hE hEdis hsize' (fun v _=>hQdeg v) hsExt hdExt hdeg he
#print axioms shapeB_original_support_no
end WindowStructure
