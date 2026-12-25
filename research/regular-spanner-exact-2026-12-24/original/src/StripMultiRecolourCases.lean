import StripMultiRecolourUniform
open Finset Classical GraphClassRows
namespace WindowStructure
variable {n:ℕ}
theorem multiWeight_add_partner {I:Type*} [DecidableEq I]
    (D:Finset (Fin n)) (pair:Fin n→Finset I) (col:Fin n→I)
    (Q:Fin n→Fin n→Prop) [DecidableRel Q] (v:Fin n) :
    multiWeight D pair col Q v+((D.filter (Q v)).card:ℤ)=
      ((D.filter (fun z=>col v∈pair z)).card:ℤ) := by
  let T:=D.filter (fun z=>col v∈pair z ∧ ¬Q v z)
  let N:=D.filter (fun z=>col v∈pair z ∧ Q v z)
  let O:=D.filter (fun z=>col v∉pair z ∧ Q v z)
  have h1:Disjoint T N := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact (mem_filter.mp hz).2.2 (mem_filter.mp hz').2.2
  have h2:Disjoint N O := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact (mem_filter.mp hz').2.1 (mem_filter.mp hz).2.1
  have he1:T∪N=D.filter (fun z=>col v∈pair z) := by
    ext z; simp [T,N]; tauto
  have he2:N∪O=D.filter (Q v) := by
    ext z; simp [N,O]; tauto
  have hcard1:=card_union_of_disjoint h1
  have hcard2:=card_union_of_disjoint h2
  rw [he1] at hcard1
  rw [he2] at hcard2
  change (T.card:ℤ)-O.card+(D.filter (Q v)).card=(D.filter (fun z=>col v∈pair z)).card
  omega
#print axioms multiWeight_add_partner

theorem recolourWeight_uniform_in {A:Fin n→Fin n→Bool} {W R X S D:Finset (Fin n)}
    {Q:Fin n→Fin n→Prop} {v:Fin n} {p:ℕ} {old:ℤ}
    (hv:v∈W) (hX:X⊆W) (hRX:Disjoint R X) (hvX:v∈X)
    (hSW:S⊆W) (hCover:W⊆S∪D) (hSD:Disjoint S D)
    (hn:∀ u∈S\X,Q v u→stripNear A W v u)
    (hold:old=((S\X).filter (Q v)).card-
      (W.filter (fun u=>v≠u∧¬Q v u∧u∈X)).card)
    (hcap:old+((D.filter (Q v)).card:ℤ)≤p) :
    old≤recolourWeight A W R X X Q v ∧ recolourWeight A W R X X Q v≤p := by
  unfold recolourWeight
  rw [recolour_weight_eq hv hX (Subset.rfl) hRX]
  have hvR:v∉R := fun h=>Finset.disjoint_left.mp hRX h hvX
  simp only [nearOpposite,filter_filter,hvX,hvR,false_and,true_and,false_or]
  let N:=(W\X).filter (fun u=>stripNear A W v u ∧ Q v u)
  let C:=(S\X).filter (Q v)
  let DD:=D.filter (Q v)
  have hsub : C⊆N := by
    intro u hu
    obtain ⟨huS,hQ⟩:=mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hSW (mem_sdiff.mp huS).1,(mem_sdiff.mp huS).2⟩,hn u huS hQ,hQ⟩
  have hsub' : N⊆C∪DD := by
    intro u hu
    obtain ⟨huW,_,hQ⟩:=mem_filter.mp hu
    rcases mem_union.mp (hCover (mem_sdiff.mp huW).1) with huS|huD
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨huS,(mem_sdiff.mp huW).2⟩,hQ⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨huD,hQ⟩)
  have hd : Disjoint C DD := by
    apply Finset.disjoint_left.mpr
    intro u hu hu'
    exact Finset.disjoint_left.mp hSD (mem_sdiff.mp (mem_filter.mp hu).1).1 (mem_filter.mp hu').1
  have h1:=card_le_card hsub
  have h2:=card_le_card hsub'
  rw [card_union_of_disjoint hd] at h2
  change old≤(N.card:ℤ)-(W.filter (fun u=>v≠u∧¬Q v u∧u∈X)).card ∧
    (N.card:ℤ)-(W.filter (fun u=>v≠u∧¬Q v u∧u∈X)).card≤p
  change old=(C.card:ℤ)-(W.filter (fun u=>v≠u∧¬Q v u∧u∈X)).card at hold
  change old+((DD.card):ℤ)≤p at hcap
  omega
#print axioms recolourWeight_uniform_in
theorem recolour_uniform_main {I:Type*} [DecidableEq I]
    {A:Fin n→Fin n→Bool} {W S D:Finset (Fin n)}
    (col:Fin n→I) (pair:Fin n→Finset I) (Q:Fin n→Fin n→Prop)
    {a c:I} (hac:a≠c) {p q:ℕ} (hSW:S⊆W) (hCover:W⊆S∪D) (hSD:Disjoint S D)
    (hP:∀ v∈S,(D.filter (fun z=>col v∈pair z)).card≤p)
    (hPother:∀ v∈S,col v≠a→col v≠c→(D.filter (fun z=>col v∈pair z)).card≤q)
    (hcross:∀ v∈S,∀ u∈S,col v≠col u→Q v u→stripNear A W v u)
    (hidentity:∀ v∈S,multiWeight D pair col Q v =
       ((S.filter (fun u=>col u≠col v ∧ Q v u)).card:ℤ) -
       (S.filter (fun u=>u≠v ∧ col u=col v ∧ ¬Q v u)).card)
    (hY:(S.filter (fun v=>col v≠a∧col v≠c)).card≤p+1-q)
    (hqp:q≤p)
    (hD:∀ z∈D,(S.filter (Q z)).card≤p) :
    let R:=S.filter (fun v=>col v=a)
    let X:=S.filter (fun v=>col v=c)
    let Y:=S.filter (fun v=>col v≠a∧col v≠c)
    let w:=recolourWeight A W R X X Q
    (∀ v∈R,w v=multiWeight D pair col Q v-((Y.filter (Q v)).card:ℤ) ∧ w v≤p) ∧
    (∀ v∈X,multiWeight D pair col Q v≤w v ∧ w v≤p) ∧
    (∀ v∈Y,w v=((X.filter (Q v)).card:ℤ) ∧ w v≤p) ∧
    (∀ v∈W∩D,0≤w v ∧ w v≤p) := by
  classical
  dsimp only
  let R:=S.filter (fun v=>col v=a)
  let X:=S.filter (fun v=>col v=c)
  let Y:=S.filter (fun v=>col v≠a∧col v≠c)
  let w:=recolourWeight A W R X X Q
  have hRS:R⊆S:=filter_subset _ _
  have hXS:X⊆S:=filter_subset _ _
  have hYS:Y⊆S:=filter_subset _ _
  have hRX:Disjoint R X := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact hac ((mem_filter.mp hv).2.symm.trans (mem_filter.mp hv').2)
  have hXY:Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact (mem_filter.mp hv').2.2 (mem_filter.mp hv).2
  have hXW:X⊆W:=hXS.trans hSW
  have hPartnerCap:∀ v∈S,multiWeight D pair col Q v+((D.filter (Q v)).card:ℤ)≤p := by
    intro v hv
    rw [multiWeight_add_partner]
    exact_mod_cast hP v hv
  refine ⟨?_,?_,?_,?_⟩
  · intro v hv
    have hva:col v=a:=(mem_filter.mp hv).2
    have hvS:=hRS hv
    have hvX:v∉X := fun h=>Finset.disjoint_left.mp hRX hv h
    have hh:=recolourWeight_uniform_out (hSW hvS) hXW hRX hvX (Q:=Q) (A:=A) (by
      intro u hu hQ
      exact hcross v hvS u (hXS hu) (by rw [hva,(mem_filter.mp hu).2]; exact hac) hQ)
    change w v=_ at hh
    have he1 : (S.filter (fun u=>col u≠col v ∧ Q v u))=(X.filter (Q v))∪(Y.filter (Q v)) := by
      ext u
      simp [X,Y,hva]
      by_cases h:col u=c
      · simp [h,Ne.symm hac]
      · simp [h,and_assoc]
    have hdis:Disjoint (X.filter (Q v)) (Y.filter (Q v)) :=
      hXY.mono (filter_subset _ _) (filter_subset _ _)
    have he2 : W.filter (fun u=>v≠u∧¬Q v u∧v∈R∧u∈R)=
      S.filter (fun u=>u≠v∧col u=col v∧¬Q v u) := by
      ext u
      simp only [mem_filter,hva,R]
      constructor
      · rintro ⟨_,hne,hN,_,hu,hua⟩; exact ⟨hu,Ne.symm hne,hua,hN⟩
      · rintro ⟨hu,hne,hua,hN⟩; exact ⟨hSW hu,Ne.symm hne,hN,⟨hvS,trivial⟩,hu,hua⟩
    rw [he2] at hh
    have hOld:=hidentity v hvS
    rw [he1,card_union_of_disjoint hdis] at hOld
    have hcap:=hPartnerCap v hvS
    change w v=multiWeight D pair col Q v-((Y.filter (Q v)).card:ℤ) ∧ w v≤p
    omega
  · intro v hv
    have hvS:=hXS hv
    have hvc:col v=c:=(mem_filter.mp hv).2
    have he1 : S\X=S.filter (fun u=>col u≠col v) := by
      ext u; simp [X,hvc,mem_sdiff]; tauto
    have he2 : W.filter (fun u=>v≠u∧¬Q v u∧u∈X)=
      S.filter (fun u=>u≠v∧col u=col v∧¬Q v u) := by
      ext u
      simp only [mem_filter,hvc,X]
      constructor
      · rintro ⟨_,hne,hN,hu,hua⟩; exact ⟨hu,Ne.symm hne,hua,hN⟩
      · rintro ⟨hu,hne,hua,hN⟩; exact ⟨hSW hu,Ne.symm hne,hN,hu,hua⟩
    apply recolourWeight_uniform_in (S:=S) (D:=D) (hSW hvS) hXW hRX hv hSW hCover hSD
    · intro u hu hQ
      have hu' := mem_sdiff.mp hu
      apply hcross v hvS u hu'.1 _ hQ
      intro he
      exact hu'.2 (mem_filter.mpr ⟨hu'.1,he.symm.trans hvc⟩)
    · rw [he1,filter_filter,he2]
      exact hidentity v hvS
    · exact hPartnerCap v hvS
  · intro v hv
    have hvS:=hYS hv
    obtain ⟨hna,hnc⟩:col v≠a∧col v≠c := (mem_filter.mp hv).2
    have hvX:v∉X:=fun h=>hnc (mem_filter.mp h).2
    have hvR:v∉R:=fun h=>hna (mem_filter.mp h).2
    have hh:=recolourWeight_uniform_out (hSW hvS) hXW hRX hvX (Q:=Q) (A:=A) (by
      intro u hu hQ
      exact hcross v hvS u (hXS hu) (by rw [(mem_filter.mp hu).2]; exact hnc) hQ)
    change w v=_ at hh
    simp [hvR] at hh
    have hsub : X.filter (Q v)⊆S.filter (fun u=>col u≠col v∧Q v u) := by
      intro u hu
      obtain ⟨huX,hQ⟩:=mem_filter.mp hu
      exact mem_filter.mpr ⟨hXS huX,by rw [(mem_filter.mp huX).2]; exact Ne.symm hnc,hQ⟩
    have hsub2 : S.filter (fun u=>u≠v∧col u=col v∧¬Q v u)⊆Y.erase v := by
      intro u hu
      obtain ⟨huS,hne,hcol,_⟩:=mem_filter.mp hu
      exact mem_erase.mpr ⟨hne,mem_filter.mpr ⟨huS,by rw [hcol]; exact ⟨hna,hnc⟩⟩⟩
    have h1:=card_le_card hsub
    have h2:=card_le_card hsub2
    rw [card_erase_of_mem hv] at h2
    have hOld:=hidentity v hvS
    have hcap:=hPother v hvS hna hnc
    have hpartner:=multiWeight_add_partner D pair col Q v
    have hYpos:=card_pos.mpr ⟨v,hv⟩
    change Y.card≤p+1-q at hY
    change (S.filter (fun u=>u≠v∧col u=col v∧¬Q v u)).card≤Y.card-1 at h2
    have hYs : Y.card+q≤p+1 := by omega
    change w v=((X.filter (Q v)).card:ℤ) ∧ w v≤p
    refine ⟨hh,?_⟩
    omega
  · intro v hv
    obtain ⟨hvW,hvD⟩:=mem_inter.mp hv
    have hvR:v∉R:=fun h=>Finset.disjoint_left.mp hSD (hRS h) hvD
    have hvX:v∉X:=fun h=>Finset.disjoint_left.mp hSD (hXS h) hvD
    apply recolourWeight_uniform_double hvW hXW hRX hvX hvR
    exact (card_le_card (filter_subset_filter _ hXS)).trans (hD v hvD)
#print axioms recolour_uniform_main
end WindowStructure
