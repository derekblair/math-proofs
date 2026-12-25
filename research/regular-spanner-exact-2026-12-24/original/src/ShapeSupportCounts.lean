import StripMultiComplete
open Finset Classical GraphClassRows
namespace WindowStructure
variable {n:ℕ}
theorem strip_support_balance {W Z:Finset (Fin n)} {Q:Fin n→Fin n→Prop} {v:Fin n}
    (hZ:Z⊆W) (hv:v∈Z) (hloop:¬Q v v)
    (hdeg:(W.filter (Q v)).card=Z.card-1) :
    ((Z.erase v).filter (fun u=>¬Q v u)).card=((W\Z).filter (Q v)).card := by
  let N:=Z.filter (Q v)
  have hsub:N⊆Z.erase v := by
    intro u hu
    have ⟨huZ,huQ⟩:=mem_filter.mp hu
    refine mem_erase.mpr ⟨?_,huZ⟩
    intro h; subst u; exact hloop huQ
  have hN:(Z.erase v).filter (Q v)=N := by
    ext u
    simp only [N,mem_filter,mem_erase]
    constructor
    · rintro ⟨⟨_,hu⟩,hq⟩; exact ⟨hu,hq⟩
    · rintro ⟨hu,hq⟩; exact ⟨⟨fun h=>hloop (h ▸ hq),hu⟩,hq⟩
  have hpart : W.filter (Q v)=N∪((W\Z).filter (Q v)) := by
    ext u; simp [N,mem_sdiff]
    constructor
    · rintro ⟨hu,hq⟩
      by_cases h:u∈Z
      · exact Or.inl ⟨h,hq⟩
      · exact Or.inr ⟨⟨hu,h⟩,hq⟩
    · rintro (⟨hu,hq⟩|⟨⟨hu,_⟩,hq⟩)
      · exact ⟨hZ hu,hq⟩
      · exact ⟨hu,hq⟩
  have hd:Disjoint N ((W\Z).filter (Q v)) := by
    apply Finset.disjoint_left.mpr
    intro u h1 h2
    exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
  rw [hpart,card_union_of_disjoint hd] at hdeg
  rw [filter_not,hN,card_sdiff_of_subset hsub,card_erase_of_mem hv]
  omega
#print axioms strip_support_balance
theorem shapeB_single_identity {I:Type*} [DecidableEq I]
    (S D:Finset (Fin n)) (col:Fin n→I) (pair:Fin n→Finset I)
    (Q:Fin n→Fin n→Prop) {v:Fin n}
    (hv:v∈S) (hSD:Disjoint S D) (hl:¬Q v v)
    (hdeg:((S∪D).filter (Q v)).card =
       ((S.filter (fun u=>col u=col v))∪(D.filter (fun z=>col v∈pair z))).card-1) :
    multiWeight D pair col Q v =
      ((S.filter (fun u=>col u≠col v ∧ Q v u)).card:ℤ) -
      (S.filter (fun u=>u≠v ∧ col u=col v ∧ ¬Q v u)).card := by
  let Z:=(S.filter (fun u=>col u=col v))∪(D.filter (fun z=>col v∈pair z))
  have hZ:Z⊆S∪D := union_subset (filter_subset _ _ |>.trans subset_union_left) (filter_subset _ _ |>.trans subset_union_right)
  have hvZ:v∈Z:=mem_union_left _ (mem_filter.mpr ⟨hv,rfl⟩)
  have h:=strip_support_balance hZ hvZ hl hdeg
  let own:=S.filter (fun u=>u≠v∧col u=col v∧¬Q v u)
  let t:=D.filter (fun z=>col v∈pair z∧¬Q v z)
  let off:=D.filter (fun z=>col v∉pair z∧Q v z)
  let cross:=S.filter (fun u=>col u≠col v∧Q v u)
  have h1:(Z.erase v).filter (fun u=>¬Q v u)=own∪t := by
    ext u
    simp only [Z,own,t,mem_filter,mem_erase,mem_union]
    constructor
    · rintro ⟨⟨hne,hu|hu⟩,hQ⟩
      · exact Or.inl ⟨hu.1,hne,hu.2,hQ⟩
      · exact Or.inr ⟨hu.1,hu.2,hQ⟩
    · rintro (⟨hu,hne,hcol,hQ⟩|⟨hu,hpair,hQ⟩)
      · exact ⟨⟨hne,Or.inl ⟨hu,hcol⟩⟩,hQ⟩
      · have hne:u≠v:=fun he=>Finset.disjoint_left.mp hSD hv (he ▸ hu)
        exact ⟨⟨hne,Or.inr ⟨hu,hpair⟩⟩,hQ⟩
  have h2:((S∪D)\Z).filter (Q v)=cross∪off := by
    ext u
    simp only [Z,cross,off,mem_filter,mem_sdiff,mem_union]
    constructor
    · rintro ⟨⟨hu|hu,hn⟩,hQ⟩
      · exact Or.inl ⟨hu,fun hcol=>hn (Or.inl ⟨hu,hcol⟩),hQ⟩
      · exact Or.inr ⟨hu,fun hpair=>hn (Or.inr ⟨hu,hpair⟩),hQ⟩
    · rintro (⟨hu,hcol,hQ⟩|⟨hu,hpair,hQ⟩)
      · exact ⟨⟨Or.inl hu,fun h=>h.elim (fun h=>hcol h.2) (fun h=>Finset.disjoint_left.mp hSD hu h.1)⟩,hQ⟩
      · exact ⟨⟨Or.inr hu,fun h=>h.elim (fun h=>Finset.disjoint_left.mp hSD h.1 hu) (fun h=>hpair h.2)⟩,hQ⟩
  have hd1:Disjoint own t:=hSD.mono (filter_subset _ _) (filter_subset _ _)
  have hd2:Disjoint cross off:=hSD.mono (filter_subset _ _) (filter_subset _ _)
  change ((Z.erase v).filter (fun u=>¬Q v u)).card=(((S∪D)\Z).filter (Q v)).card at h
  rw [h1,h2,card_union_of_disjoint hd1,card_union_of_disjoint hd2] at h
  change (t.card:ℤ)-off.card=(cross.card:ℤ)-own.card
  omega
#print axioms shapeB_single_identity
theorem shapeB_double_count {I:Type*} [DecidableEq I]
    (S D:Finset (Fin n)) (col:Fin n→I) (pair:Fin n→Finset I)
    (Q:Fin n→Fin n→Prop) {z:Fin n} {p j:ℕ}
    (hz:z∈D) (hSD:Disjoint S D) (hl:¬Q z z)
    (hD:D.card=p) (hpair:(pair z).Nonempty)
    (hdeg:let Z:=(S.filter (fun v=>col v∈pair z))∪(D.filter (fun u=>(pair u∩pair z).Nonempty))
       Z.card+(D.filter (fun u=>pair u=pair z)).card≥((S∪D).filter (Q z)).card+j+2*p) :
    ((S.filter (fun v=>col v∈pair z∧¬Q z v)).card+
        (D.filter (fun u=>pair u=pair z)).card≥j+p+(S.filter (fun v=>col v∉pair z∧Q z v)).card) ∧
      j≤(S.filter (fun v=>¬Q z v)).card := by
  let T:=S.filter (fun v=>col v∈pair z∧¬Q z v)
  let O:=S.filter (fun v=>col v∉pair z∧Q z v)
  let DD:=D.filter (fun u=>u≠z∧(pair u∩pair z).Nonempty∧¬Q z u)
  let Z:=(S.filter (fun v=>col v∈pair z))∪(D.filter (fun u=>(pair u∩pair z).Nonempty))
  let o:=(D.filter (fun u=>pair u=pair z)).card
  let N:=Z.filter (Q z)
  let M:=(Z.erase z).filter (fun u=>¬Q z u)
  let C:=(S∪D).filter (Q z)
  have hzZ:z∈Z:=mem_union_right _ (mem_filter.mpr ⟨hz,by simpa using hpair⟩)
  have hZ:Z⊆S∪D:=union_subset ((filter_subset _ _).trans subset_union_left) ((filter_subset _ _).trans subset_union_right)
  have hN: N⊆Z.erase z := by
    intro u hu
    have ⟨huZ,huQ⟩:=mem_filter.mp hu
    refine mem_erase.mpr ⟨?_,huZ⟩
    intro h; subst u; exact hl huQ
  have hpart:Z.erase z=N∪M := by
    ext u
    simp only [N,M,mem_erase,mem_union,mem_filter]
    constructor
    · rintro ⟨hne,hu⟩
      by_cases h:Q z u
      · exact Or.inl ⟨hu,h⟩
      · exact Or.inr ⟨⟨hne,hu⟩,h⟩
    · rintro (⟨hu,hQ⟩|⟨⟨hne,hu⟩,_⟩)
      · exact ⟨fun h=>hl (h ▸ hQ),hu⟩
      · exact ⟨hne,hu⟩
  have hdis:Disjoint N M := by
    apply Finset.disjoint_left.mpr
    intro u hu hu'
    exact (mem_filter.mp hu').2 (mem_filter.mp hu).2
  have hcard := card_union_of_disjoint hdis
  rw [←hpart,card_erase_of_mem hzZ] at hcard
  have hM:M=T∪DD := by
    ext u
    simp only [M,Z,T,DD,mem_filter,mem_erase,mem_union]
    constructor
    · rintro ⟨⟨hne,h|h⟩,hQ⟩
      · exact Or.inl ⟨h.1,h.2,hQ⟩
      · exact Or.inr ⟨h.1,hne,h.2,hQ⟩
    · rintro (⟨hu,hc,hQ⟩|⟨hu,hne,hc,hQ⟩)
      · have hne:u≠z:=fun he=>Finset.disjoint_left.mp hSD hu (he.symm ▸ hz)
        exact ⟨⟨hne,Or.inl ⟨hu,hc⟩⟩,hQ⟩
      · exact ⟨⟨hne,Or.inr ⟨hu,hc⟩⟩,hQ⟩
  have hdis2:Disjoint T DD:=hSD.mono (filter_subset _ _) (filter_subset _ _)
  rw [hM,card_union_of_disjoint hdis2] at hcard
  have hDD:DD⊆D.erase z := by
    intro u hu
    exact mem_erase.mpr ⟨(mem_filter.mp hu).2.1,(mem_filter.mp hu).1⟩
  have hDDc:=card_le_card hDD
  rw [card_erase_of_mem hz,hD] at hDDc
  have hdis3:Disjoint N O := by
    apply Finset.disjoint_left.mpr
    intro u hu hu'
    obtain ⟨huZ,_⟩:=mem_filter.mp hu
    obtain ⟨huS,huNe,_⟩:=mem_filter.mp hu'
    rcases mem_union.mp huZ with h|h
    · exact huNe (mem_filter.mp h).2
    · exact Finset.disjoint_left.mp hSD huS (mem_filter.mp h).1
  have hNO:N∪O⊆C := by
    intro u hu
    rcases mem_union.mp hu with h|h
    · exact mem_filter.mpr ⟨hZ (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    · exact mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
  have hNOc:=card_le_card hNO
  rw [card_union_of_disjoint hdis3] at hNOc
  change Z.card+o≥C.card+j+2*p at hdeg
  have ho:o≤p:=by rw [←hD]; exact card_le_card (filter_subset _ _)
  have hpos:1≤Z.card:=card_pos.mpr ⟨z,hzZ⟩
  have hp:1≤p:=by rw [←hD]; exact card_pos.mpr ⟨z,hz⟩
  have h1:T.card+o≥j+p+O.card:=by omega
  have h2:T⊆S.filter (fun v=>¬Q z v) := by
    intro v hv; exact mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.2⟩
  have hc:=card_le_card h2
  exact ⟨h1,by omega⟩
#print axioms shapeB_double_count
theorem shapeB_bipartite_count {V:Type*} [DecidableEq V] (S D:Finset V)
    (P:V→V→Prop) :
    (∑ z∈D,(S.filter (fun v=>P v z)).card)=(∑ v∈S,(D.filter (P v)).card) := by
  calc
    _ = ∑ z∈D,∑ v∈S,(if P v z then 1 else 0) := by
      apply sum_congr rfl
      intro z hz
      rw [←sum_filter,←card_eq_sum_ones]
    _ = ∑ v∈S,∑ z∈D,(if P v z then 1 else 0) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro v hv
      rw [←sum_filter,←card_eq_sum_ones]
theorem shapeB_demand_cancel {I:Type*} [DecidableEq I]
    (S D:Finset (Fin n)) (col:Fin n→I) (pair:Fin n→Finset I)
    (Q:Fin n→Fin n→Prop) {p j:ℕ}
    (hD:D.card=p) (hsym:∀ v∈S,∀ z∈D,Q v z↔Q z v)
    (hlocal:∀ z∈D,
      (S.filter (fun v=>col v∈pair z∧¬Q z v)).card+
         (D.filter (fun u=>pair u=pair z)).card≥j+p+(S.filter (fun v=>col v∉pair z∧Q z v)).card) :
    ((p*j+∑ B∈D.image pair,(D.filter (fun v=>pair v=B)).card*(p-(D.filter (fun v=>pair v=B)).card):ℕ):ℤ)≤
      ∑ v∈S,multiWeight D pair col Q v := by
  classical
  let o:=fun B=>(D.filter (fun v=>pair v=B)).card
  let t:=fun z=>(S.filter (fun v=>col v∈pair z∧¬Q z v)).card
  let f:=fun z=>(S.filter (fun v=>col v∉pair z∧Q z v)).card
  let t':=fun v=>(D.filter (fun z=>col v∈pair z∧¬Q v z)).card
  let f':=fun v=>(D.filter (fun z=>col v∉pair z∧Q v z)).card
  have ho:∀ z∈D,o (pair z)≤p := by
    intro z hz
    rw [←hD]
    exact card_le_card (filter_subset _ _)
  have hl:∀ z∈D,j+(p-o (pair z))+f z≤t z := by
    intro z hz
    have hh:=hlocal z hz
    change t z+o (pair z)≥j+p+f z at hh
    have hb:=ho z hz
    omega
  have hsum:=sum_le_sum hl
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,hD] at hsum
  have hoSum : ∑ z∈D,(p-o (pair z))=∑ B∈D.image pair,o B*(p-o B) := by
    rw [←sum_fiberwise_of_maps_to (s:=D) (t:=D.image pair) (g:=pair) (fun v hv=>mem_image_of_mem pair hv) (fun z=>p-o (pair z))]
    apply sum_congr rfl
    intro B hB
    calc
      _ = ∑ z∈D.filter (fun v=>pair v=B),(p-o B) := by
        apply sum_congr rfl
        intro z hz
        rw [(mem_filter.mp hz).2]
      _ = _ := by rw [sum_const,nsmul_eq_mul]; rfl
  rw [hoSum] at hsum
  have ht : ∑ z∈D,t z=∑ v∈S,t' v := by
    have he : ∑ z∈D,t z=∑ z∈D,(S.filter (fun v=>col v∈pair z∧¬Q v z)).card := by
      apply sum_congr rfl
      intro z hz
      apply congrArg Finset.card
      ext v
      simp only [mem_filter]
      constructor
      · rintro ⟨hv,hc,hq⟩; exact ⟨hv,hc,fun h=>hq ((hsym v hv z hz).mp h)⟩
      · rintro ⟨hv,hc,hq⟩; exact ⟨hv,hc,fun h=>hq ((hsym v hv z hz).mpr h)⟩
    rw [he]
    convert shapeB_bipartite_count S D (fun v z=>col v∈pair z∧¬Q v z) using 1 <;>
      apply sum_congr rfl <;> intro v hv <;> apply congrArg Finset.card <;> ext z <;> simp
  have hf : ∑ z∈D,f z=∑ v∈S,f' v := by
    have he : ∑ z∈D,f z=∑ z∈D,(S.filter (fun v=>col v∉pair z∧Q v z)).card := by
      apply sum_congr rfl
      intro z hz
      apply congrArg Finset.card
      ext v
      simp only [mem_filter]
      constructor
      · rintro ⟨hv,hc,hq⟩; exact ⟨hv,hc,(hsym v hv z hz).mpr hq⟩
      · rintro ⟨hv,hc,hq⟩; exact ⟨hv,hc,(hsym v hv z hz).mp hq⟩
    rw [he]
    convert shapeB_bipartite_count S D (fun v z=>col v∉pair z∧Q v z) using 1 <;>
      apply sum_congr rfl <;> intro v hv <;> apply congrArg Finset.card <;> ext z <;> simp
  rw [ht,hf] at hsum
  change p*j+(∑ B∈D.image pair,o B*(p-o B))+(∑ v∈S,f' v)≤∑ v∈S,t' v at hsum
  change ((p*j+∑ B∈D.image pair,o B*(p-o B):ℕ):ℤ)≤∑ v∈S,((t' v:ℤ)-(f' v:ℤ))
  rw [sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum]
  omega
#print axioms shapeB_bipartite_count
#print axioms shapeB_demand_cancel
end WindowStructure
