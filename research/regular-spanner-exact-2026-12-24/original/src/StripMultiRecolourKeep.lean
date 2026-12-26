import StripMultiRecolourRestrict
open Finset Classical GraphClassRows
namespace WindowStructure
variable {n:ℕ}
theorem induced_avoid_reachWithin {A:Fin n→Fin n→Bool} {W:Finset (Fin n)} {b v u:Fin n}
    (h:AvoidReach (inducedAdj A W) b v u) : ReachWithin A W v u := by
  unfold AvoidReach at h
  unfold ReachWithin
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y hxy hstep ih => exact ih.tail (inducedAdj_true.mp hstep.2.2)

theorem stripMulti_component_labels {A:Fin n→Fin n→Bool} {W:Finset (Fin n)} {b:Fin n}
    (hb:b∉W) (hs:∀ x y,A x y=A y x) :
    ∃ L:Fin n→Fin n,
      (∀ v∈W,∀ u∈W,stripNear A W v u→L v=L u) ∧
      (∀ v∈W,∀ u∈W,L v=L u→ReachWithin A W v u) := by
  classical
  let J:=inducedAdj A W
  let B:=roots J b W
  let C:=comp J b
  have hsym:=inducedAdj_symm (W:=W) hs
  have hex : ∀ v:Fin n,∃ k:Fin n,v∈W→k∈B ∧ v∈C k := by
    intro v
    by_cases hv:v∈W
    · have hvb:v≠b:=fun h=>hb (h ▸ hv)
      obtain ⟨k,hk,hvk⟩:=root_exists hsym (mem_erase.mpr ⟨hvb,hv⟩)
      exact ⟨k,fun _=>⟨hk,comp_mem.mpr ⟨hvb,reach_symm hsym hvk⟩⟩⟩
    · exact ⟨b,fun h=>(hv h).elim⟩
  choose L hL using hex
  have hroot : ∀ v∈W,L v∈B := fun v hv=>(hL v hv).1
  have hmem : ∀ v∈W,v∈C (L v) := fun v hv=>(hL v hv).2
  refine ⟨L,?_,?_⟩
  · intro v hv u hu h
    have hq: L v∈W := (mem_erase.mp (mem_filter.mp (hroot v hv)).1).2
    have hh:=generic_near_component hb hq (hmem v hv) hu h
    exact root_sep hsym (hroot v hv) (hroot u hu)
      ((comp_mem.mp hh).2.trans (reach_symm hsym (comp_mem.mp (hmem u hu)).2))
  · intro v hv u hu he
    have hvR := (comp_mem.mp (hmem v hv)).2
    have huR := (comp_mem.mp (hmem u hu)).2
    rw [←he] at huR
    have h:= (reach_symm hsym hvR).trans huR
    exact induced_avoid_reachWithin h
#print axioms stripMulti_component_labels
theorem stripMulti_pure_own_empty {I K:Type*} [DecidableEq I] [DecidableEq K]
    {A:Fin n→Fin n→Bool} {W S D:Finset (Fin n)}
    (L:Fin n→K) (col:Fin n→I) (pair:Fin n→Finset I) (Q:Fin n→Fin n→Prop)
    {v:Fin n} {a:I} (hv:v∈S) (hva:col v=a) (hSW:S⊆W) (hSD:Disjoint S D)
    (hpure:∀ u∈W,L u=L v→u∈S ∧ col u=a)
    (hnear:∀ x∈W,∀ y∈W,stripNear A W x y→L x=L y)
    (hcross:∀ x∈S,∀ y∈S,col x≠col y→Q x y→stripNear A W x y)
    (hoff:∀ x∈S,∀ z∈D,col x∉pair z→Q x z→z∈W ∧ stripNear A W x z)
    (hidentity:multiWeight D pair col Q v =
       ((S.filter (fun u=>col u≠col v ∧ Q v u)).card:ℤ) -
       (S.filter (fun u=>u≠v ∧ col u=col v ∧ ¬Q v u)).card) :
    (S.filter (fun u=>u≠v ∧ col u=col v ∧ ¬Q v u))=∅ := by
  have he1 : S.filter (fun u=>col u≠col v ∧ Q v u)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨huS,hne,hQ⟩:=mem_filter.mp hu
    have hn:=hcross v hv u huS (Ne.symm hne) hQ
    have hh:=hpure u (hSW huS) (hnear v (hSW hv) u (hSW huS) hn).symm
    exact hne (hh.2.trans hva.symm)
  have he2 : D.filter (fun z=>col v∉pair z ∧ Q v z)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hzD,hzC,hzQ⟩:=mem_filter.mp hz
    obtain ⟨hzW,hzN⟩:=hoff v hv z hzD hzC hzQ
    have hh:=hpure z hzW (hnear v (hSW hv) z hzW hzN).symm
    exact Finset.disjoint_left.mp hSD hh.1 hzD
  unfold multiWeight at hidentity
  rw [he1,he2] at hidentity
  simp only [card_empty,Int.ofNat_zero,sub_zero,zero_sub] at hidentity
  apply card_eq_zero.mp
  omega
#print axioms stripMulti_pure_own_empty
theorem recolour_pure_label_main {K:Type*} [DecidableEq K] {W R X B:Finset (Fin n)}
    (L:Fin n→K) (orient:K→Bool) (hR:R⊆W) (_hX:X⊆W)
    (hRB:Disjoint R B) (hXB:X⊆B)
    (hBeq:B=X∪((W\R).filter (fun v=>orient (L v)=true)))
    (hMissingX:∀ k,(X.filter (fun v=>L v=k))=∅→ orient k=true)
    (hMissingR:∀ k,(R.filter (fun v=>L v=k))=∅→(X.filter (fun v=>L v=k)).Nonempty→ orient k=false) :
    (∀ v∈R,¬(∃ z∈B,L z=L v)→∀ u∈W,L u=L v→u∈R) ∧
    (∀ v∈X,¬(∃ z∈W\B,L z=L v)→∀ u∈W,L u=L v→u∈X) := by
  constructor
  · intro v hv hmono u hu hL
    have hXempty:X.filter (fun z=>L z=L v)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hmono ⟨z,hXB (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
    have ht:=hMissingX (L v) hXempty
    by_contra! hnR
    have huB:u∈B := by
      rw [hBeq]
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,hnR⟩,by rw [hL]; exact ht⟩)
    exact hmono ⟨u,huB,hL⟩
  · intro v hv hmono u hu hL
    have hRempty:R.filter (fun z=>L z=L v)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hzR,hzL⟩:=mem_filter.mp hz
      exact hmono ⟨z,mem_sdiff.mpr ⟨hR hzR,fun h=>Finset.disjoint_left.mp hRB hzR h⟩,hzL⟩
    have hXne:(X.filter (fun z=>L z=L v)).Nonempty:=⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
    have hf:=hMissingR (L v) hRempty hXne
    by_contra! hnX
    have huB:u∉B := by
      rw [hBeq]
      intro hh
      rcases mem_union.mp hh with h|h
      · exact hnX h
      · have he:orient (L u)=true:=(mem_filter.mp h).2
        rw [hL,hf] at he
        contradiction
    exact hmono ⟨u,mem_sdiff.mpr ⟨hu,huB⟩,hL⟩
#print axioms recolour_pure_label_main
theorem recolour_keep_allowed {I K:Type*} [DecidableEq I] [DecidableEq K]
    {A:Fin n→Fin n→Bool} {W S D B:Finset (Fin n)}
    (L:Fin n→K) (orient:K→Bool) (col:Fin n→I) (pair:Fin n→Finset I)
    (Q:Fin n→Fin n→Prop) {a c:I}
    (hSW:S⊆W) (hSD:Disjoint S D)
    (hnear:∀ x∈W,∀ y∈W,stripNear A W x y→L x=L y)
    (hQ:∀ x∈W,∀ y∈W,Q x y↔Q y x)
    (hcross:∀ x∈S,∀ y∈S,col x≠col y→Q x y→stripNear A W x y)
    (hoff:∀ x∈S,∀ z∈D,col x∉pair z→Q x z→z∈W ∧ stripNear A W x z)
    (hidentity:∀ v∈S,multiWeight D pair col Q v =
       ((S.filter (fun u=>col u≠col v ∧ Q v u)).card:ℤ) -
       (S.filter (fun u=>u≠v ∧ col u=col v ∧ ¬Q v u)).card)
    (hRB:Disjoint (S.filter (fun v=>col v=a)) B)
    (hXB:(S.filter (fun v=>col v=c))⊆B)
    (hBeq:B=(S.filter (fun v=>col v=c))∪((W\(S.filter (fun v=>col v=a))).filter (fun v=>orient (L v)=true)))
    (hMissingX:∀ k,((S.filter (fun v=>col v=c)).filter (fun v=>L v=k))=∅→ orient k=true)
    (hMissingR:∀ k,((S.filter (fun v=>col v=a)).filter (fun v=>L v=k))=∅→
      ((S.filter (fun v=>col v=c)).filter (fun v=>L v=k)).Nonempty→ orient k=false) :
    ∀ x∈W,∀ y∈W,recolourAllowed A W (S.filter (fun v=>col v=a)) (S.filter (fun v=>col v=c)) B Q x y→
      (∃ z∈B,L z=L x)→(∃ z∈W\B,L z=L x)→
      (∃ z∈B,L z=L y)∧(∃ z∈W\B,L z=L y) := by
  let R:=S.filter (fun v=>col v=a)
  let X:=S.filter (fun v=>col v=c)
  have hR:R⊆W:=(filter_subset _ _).trans hSW
  have hX:X⊆W:=(filter_subset _ _).trans hSW
  have hPure:=recolour_pure_label_main L orient hR hX hRB hXB hBeq hMissingX hMissingR
  intro x hx y hy hP hxB hxC
  obtain ⟨hne,hNQ,hcase⟩:=hP
  rcases hcase with ⟨hxR,hyR⟩|⟨hxX,hyX⟩|⟨_,hn⟩
  · have hyS: y∈S:=(mem_filter.mp hyR).1
    have hyc:col y=a := (mem_filter.mp hyR).2
    have hyC:y∉B := fun h=>Finset.disjoint_left.mp hRB hyR h
    refine ⟨?_,⟨y,mem_sdiff.mpr ⟨hy,hyC⟩,rfl⟩⟩
    by_contra! hmono
    have hpure:∀ u∈W,L u=L y→u∈S∧col u=a := by
      intro u hu hL
      exact mem_filter.mp (hPure.1 y hyR (by push Not; exact hmono) u hu hL)
    have he:=stripMulti_pure_own_empty L col pair Q hyS hyc hSW hSD hpure hnear hcross hoff (hidentity y hyS)
    have hxS: x∈S := (mem_filter.mp hxR).1
    have hxy:col x=col y := (mem_filter.mp hxR).2.trans hyc.symm
    have hnQ:¬Q y x := fun h=>hNQ ((hQ x hx y hy).mpr h)
    have hxown : x∈S.filter (fun u=>u≠y∧col u=col y∧¬Q y u) := mem_filter.mpr ⟨hxS,hne,hxy,hnQ⟩
    rw [he] at hxown; exact notMem_empty _ hxown
  · have hyS:y∈S:=(mem_filter.mp hyX).1
    have hyc:col y=c:=(mem_filter.mp hyX).2
    refine ⟨⟨y,hXB hyX,rfl⟩,?_⟩
    by_contra! hmono
    have hpure:∀ u∈W,L u=L y→u∈S∧col u=c := by
      intro u hu hL
      exact mem_filter.mp (hPure.2 y hyX (by push Not; exact hmono) u hu hL)
    have he:=stripMulti_pure_own_empty L col pair Q hyS hyc hSW hSD hpure hnear hcross hoff (hidentity y hyS)
    have hxS:x∈S:=(mem_filter.mp hxX).1
    have hxy:col x=col y:=(mem_filter.mp hxX).2.trans hyc.symm
    have hnQ:¬Q y x:=fun h=>hNQ ((hQ x hx y hy).mpr h)
    have hxown:x∈S.filter (fun u=>u≠y∧col u=col y∧¬Q y u):=mem_filter.mpr ⟨hxS,hne,hxy,hnQ⟩
    rw [he] at hxown; exact notMem_empty _ hxown
  · rw [←hnear x hx y hy hn]; exact ⟨hxB,hxC⟩
#print axioms recolour_keep_allowed
end WindowStructure
