import ShapeSupportCounts
open Finset Classical GraphClassRows
namespace WindowStructure
variable {n:ℕ}
theorem shapeB_support_union_count {I:Type*} [DecidableEq I]
    (S D:Finset (Fin n)) (col:Fin n→I) (pair:Fin n→Finset I)
    {a c:I} (hac:a≠c) (hSD:Disjoint S D)
    (hpair:∀ z∈D,(pair z).card=2) :
    let Z:=fun i=>(S.filter (fun v=>col v=i))∪(D.filter (fun z=>i∈pair z))
    let U:=(S.filter (fun v=>col v∈({a,c}:Finset I)))∪(D.filter (fun z=>(pair z∩{a,c}).Nonempty))
    U.card+(D.filter (fun z=>pair z={a,c})).card=(Z a).card+(Z c).card := by
  let Z:=fun i=>(S.filter (fun v=>col v=i))∪(D.filter (fun z=>i∈pair z))
  let U:=(S.filter (fun v=>col v∈({a,c}:Finset I)))∪(D.filter (fun z=>(pair z∩{a,c}).Nonempty))
  let O:=D.filter (fun z=>pair z={a,c})
  have hu:U=Z a∪Z c := by
    ext v
    simp only [U,Z,mem_union,mem_filter,mem_insert,mem_singleton]
    have h : (pair v∩{a,c}).Nonempty↔a∈pair v∨c∈pair v := by
      constructor
      · rintro ⟨i,hi⟩
        obtain ⟨hi1,hi2⟩:=mem_inter.mp hi
        rcases mem_insert.mp hi2 with rfl|hi2
        · exact Or.inl hi1
        · rw [mem_singleton.mp hi2] at hi1; exact Or.inr hi1
      · intro h
        rcases h with h|h
        · exact ⟨a,mem_inter.mpr ⟨h,mem_insert_self _ _⟩⟩
        · exact ⟨c,mem_inter.mpr ⟨h,mem_insert_of_mem (mem_singleton_self _)⟩⟩
    rw [h]; tauto
  have hi:Z a∩Z c=O := by
    ext v
    simp only [Z,O,mem_inter,mem_union,mem_filter]
    constructor
    · rintro ⟨h1,h2⟩
      rcases h1 with ⟨hvS,hva⟩|⟨hvD,hva⟩
      · rcases h2 with ⟨_,hvc⟩|⟨hvD,_⟩
        · exact (hac (hva.symm.trans hvc)).elim
        · exact (Finset.disjoint_left.mp hSD hvS hvD).elim
      · rcases h2 with ⟨hvS,_⟩|⟨_,hvc⟩
        · exact (Finset.disjoint_left.mp hSD hvS hvD).elim
        · refine ⟨hvD,?_⟩
          apply (eq_of_subset_of_card_le (s:={a,c}) (t:=pair v) ?_ ?_).symm
          · intro i hi
            rcases mem_insert.mp hi with rfl|hi
            · exact hva
            · simpa [mem_singleton.mp hi] using hvc
          · rw [hpair v hvD,card_pair hac]
    · rintro ⟨hv,he⟩
      exact ⟨Or.inr ⟨hv,by rw [he]; simp⟩,Or.inr ⟨hv,by rw [he]; simp⟩⟩
  dsimp only
  change U.card+O.card=(Z a).card+(Z c).card
  rw [hu,←hi]
  exact card_union_add_card_inter _ _
#print axioms shapeB_support_union_count

theorem shape_partner_degree_split {W:Finset (Fin n)} {Q:Fin n→Fin n→Prop} {v:Fin n}
    {E:Finset (Fin n)} {k:ℕ}
    (hQ:(univ.filter (Q v)).card=k)
    (hE:E⊆univ\W)
    (hExt:(univ\W).filter (Q v)=E) :
    (W.filter (Q v)).card+E.card=k := by
  have hp : univ.filter (Q v)=W.filter (Q v)∪E := by
    rw [←hExt]
    ext u
    simp only [mem_filter,mem_univ,true_and,mem_union,mem_sdiff]
    tauto
  have hd:Disjoint (W.filter (Q v)) E := by
    apply Finset.disjoint_left.mpr
    intro u hu huE; exact (mem_sdiff.mp (hE huE)).2 (mem_filter.mp hu).1
  rw [hp,card_union_of_disjoint hd] at hQ
  exact hQ
#print axioms shape_partner_degree_split
theorem shapeB_external_counts {I:Type*} [DecidableEq I]
    (S D:Finset (Fin n)) (col:Fin n→I) (pair:Fin n→Finset I)
    (E : I→Finset (Fin n)) (Q:Fin n→Fin n→Prop) {k p j:ℕ}
    (hSD:Disjoint S D) (hD:D.card=p) (hk:k+2=j+2*p)
    (hpair:∀ z∈D,(pair z).card=2)
    (hE:∀ i,E i⊆univ\(S∪D))
    (hEdis:∀ i l,i≠l→Disjoint (E i) (E l))
    (hsize:∀ i,(E i).card+((S.filter (fun v=>col v=i))∪(D.filter (fun z=>i∈pair z))).card=k+1)
    (hQdeg:∀ v∈S∪D,(univ.filter (Q v)).card=k)
    (hExtS:∀ v∈S,(univ\(S∪D)).filter (Q v)=E (col v))
    (hExtD:∀ z∈D,∀ i l,i≠l→pair z={i,l}→(univ\(S∪D)).filter (Q z)=E i∪E l)
    (hloop:∀ v∈S∪D,¬Q v v)
    (hsym:∀ v∈S,∀ z∈D,Q v z↔Q z v) :
    (∀ v∈S,multiWeight D pair col Q v =
       ((S.filter (fun u=>col u≠col v ∧ Q v u)).card:ℤ) -
       (S.filter (fun u=>u≠v ∧ col u=col v ∧ ¬Q v u)).card) ∧
    (((p*j+∑ B∈D.image pair,(D.filter (fun v=>pair v=B)).card*(p-(D.filter (fun v=>pair v=B)).card):ℕ):ℤ)≤
       ∑ v∈S,multiWeight D pair col Q v) ∧
    (∀ z∈D,j≤(S.filter (fun v=>¬Q z v)).card) := by
  let Z:=fun i=>(S.filter (fun v=>col v=i))∪(D.filter (fun z=>i∈pair z))
  have hsingle:∀ v∈S,((S∪D).filter (Q v)).card=(Z (col v)).card-1 := by
    intro v hv
    have hh:=shape_partner_degree_split (hQdeg v (mem_union_left _ hv)) (hE (col v)) (hExtS v hv)
    have hsize' := hsize (col v)
    change (E (col v)).card+(Z (col v)).card=k+1 at hsize'
    omega
  have hdouble : ∀ z∈D,((S.filter (fun v=>col v∈pair z∧¬Q z v)).card+
        (D.filter (fun u=>pair u=pair z)).card≥j+p+(S.filter (fun v=>col v∉pair z∧Q z v)).card) ∧
      j≤(S.filter (fun v=>¬Q z v)).card := by
    intro z hz
    obtain ⟨i,l,hil,hilE⟩:=card_eq_two.mp (hpair z hz)
    have he: (E i∪E l).card=(E i).card+(E l).card:=card_union_of_disjoint (hEdis i l hil)
    have hdegree:=shape_partner_degree_split (hQdeg z (mem_union_right _ hz)) (union_subset (hE i) (hE l)) (hExtD z hz i l hil hilE)
    rw [he] at hdegree
    have hsum:=shapeB_support_union_count S D col pair hil hSD hpair
    dsimp only at hsum
    have hsi:=hsize i
    have hsl:=hsize l
    have hne:(pair z).Nonempty:=card_pos.mp (by rw [hpair z hz]; decide)
    apply shapeB_double_count S D col pair Q hz hSD (hloop z (mem_union_right _ hz)) hD hne
    dsimp only
    rw [hilE]
    omega
  refine ⟨?_,?_,fun z hz=>(hdouble z hz).2⟩
  · intro v hv
    exact shapeB_single_identity S D col pair Q hv hSD (hloop v (mem_union_left _ hv)) (hsingle v hv)
  · exact shapeB_demand_cancel S D col pair Q hD hsym (fun z hz=>(hdouble z hz).1)
#print axioms shapeB_external_counts
theorem shapeB_cross_near {I:Type*} [DecidableEq I]
    (S D:Finset (Fin n)) (col:Fin n→I) (pair:Fin n→Finset I)
    (E:I→Finset (Fin n)) (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (hs:∀ v u,A v u=A u v) (hAQ:∀ v u,A v u=true→Q v u)
    (hcover:∀ v∈S,∀ u∈S∪D,Q v u→stripNear A univ v u)
    (hEdis:∀ i l,i≠l→Disjoint (E i) (E l))
    (hExtS:∀ v∈S,(univ\(S∪D)).filter (Q v)=E (col v))
    (hExtD:∀ z∈D,∀ i l,i≠l→pair z={i,l}→(univ\(S∪D)).filter (Q z)=E i∪E l)
    (hpair:∀ z∈D,(pair z).card=2) :
    (∀ v∈S,∀ u∈S,col v≠col u→Q v u→stripNear A (S∪D) v u) ∧
    (∀ v∈S,∀ z∈D,col v∉pair z→Q v z→z∈S∪D ∧ stripNear A (S∪D) v z) := by
  let W:=S∪D
  have houtside : ∀ v∈S,∀ x∉W,Q v x→x∈E (col v) := by
    intro v hv x hx hQ
    rw [←hExtS v hv]
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hx⟩,hQ⟩
  constructor
  · intro v hv u hu hne hQ'
    rcases hcover v hv u (mem_union_left _ hu) hQ' with h|h|⟨x,_,hvx,hxu⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · by_cases hx:x∈W
      · exact Or.inr (Or.inr ⟨x,hx,hvx,hxu⟩)
      · have hvE:=houtside v hv x hx (hAQ _ _ hvx)
        have huE:=houtside u hu x hx (hAQ u x (by rw [hs]; exact hxu))
        exact (Finset.disjoint_left.mp (hEdis _ _ hne) hvE huE).elim
  · intro v hv z hz hne hQ'
    have hzW:z∈W:=mem_union_right _ hz
    refine ⟨hzW,?_⟩
    rcases hcover v hv z hzW hQ' with h|h|⟨x,_,hvx,hxz⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · by_cases hx:x∈W
      · exact Or.inr (Or.inr ⟨x,hx,hvx,hxz⟩)
      · obtain ⟨i,l,hil,heil⟩:=card_eq_two.mp (hpair z hz)
        have hvE:=houtside v hv x hx (hAQ _ _ hvx)
        have hzE:x∈E i∪E l := by
          rw [←hExtD z hz i l hil heil]
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hx⟩,hAQ z x (by rw [hs]; exact hxz)⟩
        have hvi:col v≠i := fun h=>hne (by rw [heil,h]; simp)
        have hvl:col v≠l := fun h=>hne (by rw [heil,h]; simp)
        rcases mem_union.mp hzE with h|h
        · exact (Finset.disjoint_left.mp (hEdis _ _ hvi) hvE h).elim
        · exact (Finset.disjoint_left.mp (hEdis _ _ hvl) hvE h).elim
#print axioms shapeB_cross_near
theorem shapeB_regular_support_no {I:Type*} [DecidableEq I]
    (S D:Finset (Fin n)) (C:Finset I) (col:Fin n→I) (pair:Fin n→Finset I)
    (E:I→Finset (Fin n)) (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    {b:Fin n} {a c:I} {k p r:ℕ}
    (ha:a∈C) (hc:c∈C) (hac:a≠c)
    (hp:3≤p) (hr:p≤r) (hr':r≤2*p-3) (hk:k+2=4*p+r)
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
    (hdeg:∀ v∈S,∃ u∈S∪D,A v u=true)
    (he:(insideEdges A (S∪D)).card+2≤2*p+r+HubEndpointCheck.strip p (2*p+r)) : False := by
  have hpair2 : ∀ z∈D,(pair z).card=2 := fun z hz=>(hpair z hz).1
  have hsD : ∀ v∈S,∀ z∈D,Q v z↔Q z v :=
    fun v hv z hz=>hQsym v (mem_union_left _ hv) z (mem_union_right _ hz)
  have hk':k+2=(2*p+r)+2*p := by omega
  have hcounts:=shapeB_external_counts S D col pair E Q hSD hD hk' hpair2 hE hEdis hsize hQdeg hExtS hExtD hQloop hsD
  have hn:=shapeB_cross_near S D col pair E A Q hs hAQ hcover hEdis hExtS hExtD hpair2
  exact stripMulti_actual_frame_no C col pair Q ha hc hac hp hr hr' hb subset_union_left hs hl hdeg hcol hD hpair hmain hmax hn.1 hcounts.1 hcounts.2.1 hcounts.2.2 hSD Subset.rfl hQsym (fun v _ u _=>hAQ v u) hn.2 he
#print axioms shapeB_regular_support_no
end WindowStructure
