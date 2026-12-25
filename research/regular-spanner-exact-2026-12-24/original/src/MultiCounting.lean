import ShapeAHubExterior
open Finset Classical GraphClassRows
namespace WindowStructure
theorem multi_counting_scalar {K:Type*} [DecidableEq K]
    (B:Finset K) (s f:K→ℕ) {p q j penalty:ℕ}
    (hp:1≤p) (hj:1≤j)
    (hq:q*q≤penalty)
    (hlocal:∀ i∈B,1≤s i ∧ f i≤stripMultiU p q (s i))
    (hd:p*j+penalty≤∑ i∈B,f i) :
    let N:=1+∑ i∈B,(s i-1)
    2*p*j≤N*N ∧ j+1-j/(2*p)≤N := by
  let e:=∑ i∈B,(s i-1)
  let F:=∑ i∈B,f i
  let N:=1+e
  have hne:B.Nonempty := by
    by_contra! h
    have he:B=∅:=h
    simp [he] at hd
    have hpos:0<p*j:=Nat.mul_pos (by omega) (by omega)
    omega
  obtain ⟨m,hm,hmax⟩:=exists_max_image B s hne
  have hM:=hlocal m hm
  have hsq : f m≤(s m*s m+q*q)/2 := hM.2.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hs2: f m*2≤s m*s m+q*q := (Nat.le_div_iff_mul_le (by decide : 0<2)).mp hsq
  let C:=B.erase m
  let er:=∑ i∈C,(s i-1)
  let fr:=∑ i∈C,f i
  have hE : er+(s m-1)=e := sum_erase_add B (fun i=>s i-1) hm
  have hF : fr+f m=F := sum_erase_add B f hm
  have hN:N=s m+er := by dsimp [N]; omega
  have hfr:fr≤s m*er := by
    dsimp [fr,er]
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hh:=hlocal i (mem_erase.mp hi).2
    have h1:f i≤s i*(s i-1) := hh.2.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    exact h1.trans (Nat.mul_le_mul_right _ (hmax i (mem_erase.mp hi).2))
  constructor
  · change 2*p*j≤N*N
    change p*j+penalty≤F at hd
    zify at hq hs2 hF hN hfr hd ⊢
    have hn:=sq_nonneg (er:ℤ)
    nlinarith only [hq,hs2,hF,hN,hfr,hd,hn]
  · change j+1-j/(2*p)≤N
    have hl : ∀ i∈B,(2*p-1)*f i≤2*p*p*(s i-1) := by
      intro i hi
      have hh:=hlocal i hi
      have h1 : f i≤2*p*p*(s i-1)/(2*p-1):=hh.2.trans (min_le_left _ _)
      have h2 := (Nat.le_div_iff_mul_le (by omega : 0<2*p-1)).mp h1
      simpa [mul_comm (2*p-1)] using h2
    have hsum:=sum_le_sum hl
    rw [←mul_sum,←mul_sum] at hsum
    change (2*p-1)*F≤2*p*p*e at hsum
    have hlow : p*j≤F := by change p*j+penalty≤F at hd; omega
    have hl1:=Nat.mul_le_mul_left (2*p-1) hlow
    have hp' : 0<p := by omega
    have hh : p*((2*p-1)*j)≤p*(2*p*e) := by
      calc
        _=(2*p-1)*(p*j) := by ring
        _≤2*p*p*e := hl1.trans hsum
        _=_ := by ring
    have hh' := (Nat.le_of_mul_le_mul_left hh hp')
    by_cases he:e≥j
    · change j+1-j/(2*p)≤1+e
      exact (Nat.sub_le _ _).trans (by simpa [Nat.add_comm] using Nat.add_le_add_right he 1)
    · have hej:e≤j := by omega
      have hc: (j-e)*(2*p)≤j := by
        zify [hej,show 1≤2*p by omega] at hh' ⊢
        nlinarith only [hh']
      have hh'' := (Nat.le_div_iff_mul_le (by omega : 0<2*p)).mpr hc
      change j+1-j/(2*p)≤1+e
      omega
#print axioms multi_counting_scalar
theorem multi_counting_actual {I:Type*} [DecidableEq I]
    {A:Fin n→Fin n→Bool} {W S D:Finset (Fin n)} {b:Fin n}
    (C:Finset I) (col:Fin n→I) (pair:Fin n→Finset I)
    (Q:Fin n→Fin n→Prop) {p j:ℕ} {a c:I}
    (ha:a∈C) (hc:c∈C) (hac:a≠c)
    (hp:1≤p) (hj:1≤j)
    (hb:b∉W) (hSW:S⊆W) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hdeg:∀ v∈S,∃ u∈W,A v u=true)
    (hcol:∀ v∈S,col v∈C) (hD:D.card=p)
    (hpair:∀ v∈D,(pair v).card=2∧pair v⊆C)
    (hmain:{a,c}∈D.image pair)
    (hmax:∀ B∈D.image pair,(D.filter (fun v=>pair v=B)).card≤(D.filter (fun v=>pair v={a,c})).card)
    (hcross:∀ v∈S,∀ u∈S,col v≠col u→Q v u→stripNear A W v u)
    (hidentity:∀ v∈S,multiWeight D pair col Q v =
       ((S.filter (fun u=>col u≠col v ∧ Q v u)).card:ℤ) -
       (S.filter (fun u=>u≠v ∧ col u=col v ∧ ¬Q v u)).card)
    (hdemand:((p*j+∑ B∈D.image pair,(D.filter (fun v=>pair v=B)).card*(p-(D.filter (fun v=>pair v=B)).card):ℕ):ℤ)≤
       ∑ v∈S,multiWeight D pair col Q v) :
    let N:=1+(insideEdges A W).card
    2*p*j≤N*N ∧ j+1-j/(2*p)≤N := by
  classical
  dsimp only
  let P:=fun i=>(D.filter (fun z=>i∈pair z)).card
  let o:=fun B=>(D.filter (fun z=>pair z=B)).card
  let q:=p-o {a,c}
  let penalty:=∑ B∈D.image pair,o B*(p-o B)
  let w:=multiWeight D pair col Q
  have hqp:q≤p:=Nat.sub_le _ _
  have ho:o {a,c}≤p:=by rw [←hD]; exact card_le_card (filter_subset _ _)
  have hosum:∑ B∈D.image pair,o B=p := by
    rw [←hD]
    simpa [o] using (sum_fiberwise_of_maps_to (fun v hv=>mem_image_of_mem pair hv) (fun _:Fin n=>(1:ℕ)))
  have hqeq:o {a,c}=p-q := by dsimp [q]; omega
  have hpen:=stripMulti_pair_penalty (D.image pair) o hmain hosum hqeq hqp hmax
  have hpen':q*q≤penalty := (Nat.mul_le_mul_right q hqp).trans hpen.1
  have hcap:=stripMulti_double_capacity D C pair (a:=a) (b:=c) hpair
  dsimp only at hcap; rw [hD] at hcap
  obtain ⟨L,hL,hcost⟩:=stripMulti_actual_components hb hSW hs hl hdeg
  let B:=S.image L
  let T:=fun i=>S.filter (fun v=>L v=i)
  let s:=fun i=>(T i).card
  let f:=fun i=>(∑ v∈T i,w v).toNat
  have hm:∀ v∈S,L v∈B:=fun v hv=>mem_image_of_mem _ hv
  have hlocal : ∀ i∈B,1≤s i ∧ f i≤stripMultiU p q (s i) := by
    intro i hi
    obtain ⟨v,hv,hL'⟩:=mem_image.mp hi
    have hne:(T i).Nonempty:=⟨v,mem_filter.mpr ⟨hv,hL'⟩⟩
    refine ⟨card_pos.mpr hne,?_⟩
    apply stripMulti_vertex_supply (T i) C col P w Q hp hne ha hc hac
      (fun v hv=>hcol v (mem_filter.mp hv).1) hcap.1 hcap.2.1.le hcap.2.2
    · intro v hv
      have hh:=multiWeight_add_partner D pair col Q v
      change w v+((D.filter (Q v)).card:ℤ)=(P (col v):ℤ) at hh
      omega
    · intro v hv
      obtain ⟨hvS,hvi⟩:=mem_filter.mp hv
      have heq : S.filter (fun u=>col u≠col v∧Q v u)=(T i).filter (fun u=>col u≠col v∧Q v u) := by
        ext u
        simp only [T,mem_filter]
        constructor
        · rintro ⟨hu,hne,hQ'⟩
          exact ⟨⟨hu,(hL v (hSW hvS) u (hSW hu) (hcross v hvS u hu (Ne.symm hne) hQ')).symm.trans hvi⟩,hne,hQ'⟩
        · rintro ⟨⟨hu,_⟩,hne,hQ'⟩; exact ⟨hu,hne,hQ'⟩
      change w v≤_
      have hh:=hidentity v hvS
      change w v=_ at hh
      rw [heq] at hh
      omega
  have hF : ∑ v∈S,w v≤((∑ i∈B,f i):ℕ) := by
    rw [←sum_fiberwise_of_maps_to hm w,Nat.cast_sum]
    apply sum_le_sum
    intro i hi
    change (∑ v∈T i,w v)≤(f i:ℤ)
    dsimp [f]; omega
  have hd : p*j+penalty≤∑ i∈B,f i := Int.ofNat_le.mp (hdemand.trans hF)
  have hres:=multi_counting_scalar B s f hp hj hpen' hlocal hd
  dsimp only at hres
  have he':∑ i∈B,(s i-1)≤(insideEdges A W).card := by
    calc
      _≤∑ i∈B,max 1 (s i-1):=sum_le_sum (fun i hi=>le_max_right _ _)
      _≤_:=hcost
  have hN:1+∑ i∈B,(s i-1)≤1+(insideEdges A W).card:=by omega
  exact ⟨hres.1.trans (Nat.mul_le_mul hN hN),hres.2.trans hN⟩
#print axioms multi_counting_actual
theorem shapeB_regular_support_count {I:Type*} [DecidableEq I]
    (S D:Finset (Fin n)) (C:Finset I) (col:Fin n→I) (pair:Fin n→Finset I)
    (E:I→Finset (Fin n)) (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    {b:Fin n} {a c:I} {k p j:ℕ}
    (ha:a∈C) (hc:c∈C) (hac:a≠c)
    (hp:1≤p) (hj:1≤j) (hk:k+2=j+2*p)
    (hb:b∉S∪D) (hSD:Disjoint S D) (hD:D.card=p)
    (hcol:∀ v∈S,col v∈C) (hpair:∀ z∈D,(pair z).card=2∧pair z⊆C)
    (hmain:{a,c}∈D.image pair)
    (hmax:∀ B∈D.image pair,(D.filter (fun v=>pair v=B)).card≤(D.filter (fun v=>pair v={a,c})).card)
    (hs:∀ v u,A v u=A u v) (hl:∀ v,A v v=false)
    (hAQ:∀ v u,A v u=true→Q v u)
    (hcover:∀ v∈S,∀ u∈S∪D,Q v u→stripNear A univ v u)
    (hQsym:∀ v∈S∪D,∀ u∈S∪D,Q v u↔Q u v)
    (hQloop:∀ v∈S∪D,¬Q v v)
    (hE:∀ i,E i⊆univ\(S∪D))
    (hEdis:∀ i l,i≠l→Disjoint (E i) (E l))
    (hsize:∀ i,(E i).card+((S.filter (fun v=>col v=i))∪(D.filter (fun z=>i∈pair z))).card=k+1)
    (hQdeg:∀ v∈S∪D,(univ.filter (Q v)).card=k)
    (hExtS:∀ v∈S,(univ\(S∪D)).filter (Q v)=E (col v))
    (hExtD:∀ z∈D,∀ i l,i≠l→pair z={i,l}→(univ\(S∪D)).filter (Q z)=E i∪E l)
    (hdeg:∀ v∈S,∃ u∈S∪D,A v u=true) :
    let N:=1+(insideEdges A (S∪D)).card
    2*p*j≤N*N ∧ j+1-j/(2*p)≤N := by
  have hpair2 : ∀ z∈D,(pair z).card=2 := fun z hz=>(hpair z hz).1
  have hsD : ∀ v∈S,∀ z∈D,Q v z↔Q z v :=
    fun v hv z hz=>hQsym v (mem_union_left _ hv) z (mem_union_right _ hz)
  have hcounts:=shapeB_external_counts S D col pair E Q hSD hD hk hpair2 hE hEdis hsize hQdeg hExtS hExtD hQloop hsD
  have hn:=shapeB_cross_near S D col pair E A Q hs hAQ hcover hEdis hExtS hExtD hpair2
  exact multi_counting_actual C col pair Q ha hc hac hp hj hb subset_union_left hs hl hdeg hcol hD hpair hmain hmax hn.1 hcounts.1 hcounts.2.1
#print axioms shapeB_regular_support_count
end WindowStructure
