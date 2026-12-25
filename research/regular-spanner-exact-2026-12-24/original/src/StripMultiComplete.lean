import StripMultiRecolourKeep
open Finset Classical GraphClassRows
namespace WindowStructure
variable {n:ℕ}
theorem stripMulti_actual_frame_no {I:Type*} [DecidableEq I]
    {A:Fin n→Fin n→Bool} {W S D:Finset (Fin n)} {b:Fin n}
    (C:Finset I) (col:Fin n→I) (pair:Fin n→Finset I)
    (Q:Fin n→Fin n→Prop) 
    {p r:ℕ} {a c:I} (ha:a∈C) (hc:c∈C) (hac:a≠c)
    (hp:3≤p) (hr:p≤r) (hr':r≤2*p-3)
    (hb:b∉W) (hSW:S⊆W) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hdeg:∀ v∈S,∃ u∈W,A v u=true)
    (hcol:∀ v∈S,col v∈C) (hD:D.card=p)
    (hpair:∀ v∈D,(pair v).card=2 ∧ pair v⊆C)
    (hmain:{a,c}∈D.image pair)
    (hmax:∀ B∈D.image pair,(D.filter (fun v=>pair v=B)).card≤(D.filter (fun v=>pair v={a,c})).card)
    (hcross:∀ v∈S,∀ u∈S,col v≠col u→Q v u→stripNear A W v u)
    (hidentity:∀ v∈S,multiWeight D pair col Q v =
        ((S.filter (fun u=>col u≠col v ∧ Q v u)).card:ℤ) -
        (S.filter (fun u=>u≠v ∧ col u=col v ∧ ¬Q v u)).card)
    (hdemand:((p*(2*p+r)+∑ B∈D.image pair,
        (D.filter (fun v=>pair v=B)).card*(p-(D.filter (fun v=>pair v=B)).card):ℕ):ℤ)≤∑ v∈S,multiWeight D pair col Q v)
    (hnonpart:∀ z∈D,2*p+r≤(S.filter (fun v=>¬Q z v)).card)
    (hSD:Disjoint S D) (hCover:W⊆S∪D)
    (hQ:∀ x∈W,∀ y∈W,Q x y↔Q y x)
    (hAQ:∀ x∈W,∀ y∈W,A x y=true→Q x y)
    (hoff:∀ x∈S,∀ z∈D,col x∉pair z→Q x z→z∈W ∧ stripNear A W x z)
    (he:(insideEdges A W).card+2≤2*p+r+HubEndpointCheck.strip p (2*p+r)) :
    False := by
  classical
  let R:=S.filter (fun v=>col v=a)
  let X:=S.filter (fun v=>col v=c)
  let Y:=S.filter (fun v=>col v≠a∧col v≠c)
  let D0:=W∩D
  let Pcap:=fun i=>(D.filter (fun z=>i∈pair z)).card
  let o:=fun B=>(D.filter (fun v=>pair v=B)).card
  let q:=p-o {a,c}
  let penalty:=∑ B∈D.image pair,o B*(p-o B)
  let w:=multiWeight D pair col Q
  have hbounds:=stripMulti_actual_frame_bounds C col pair Q ha hc hac hp hr hr' hb hSW hs hl hdeg hcol hD hpair hmain hmax hcross hidentity hdemand hnonpart he
  change 2*q≤p ∧ 4*S.card≤4*(2*p+r)+3*p ∧ Y.card≤p+1-q ∧ Y.card≤2*(p-q) ∧
     (∀ z∈D,(S.filter (Q z)).card≤p) at hbounds
  have hqp:q≤p:=Nat.sub_le _ _
  have hR:R⊆S:=filter_subset _ _
  have hX:X⊆S:=filter_subset _ _
  have hY:Y⊆S:=filter_subset _ _
  have hD0:D0⊆D:=inter_subset_right
  have hRX:Disjoint R X := by
    apply Finset.disjoint_left.mpr
    intro v hv hu; exact hac ((mem_filter.mp hv).2.symm.trans (mem_filter.mp hu).2)
  have hRY:Disjoint R Y := by
    apply Finset.disjoint_left.mpr
    intro v hv hu; exact (mem_filter.mp hu).2.1 (mem_filter.mp hv).2
  have hXY:Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro v hv hu; exact (mem_filter.mp hu).2.2 (mem_filter.mp hv).2
  have hRD:Disjoint R D0:=hSD.mono hR hD0
  have hXD:Disjoint X D0:=hSD.mono hX hD0
  have hYD:Disjoint Y D0:=hSD.mono hY hD0
  have hSeq:S=R∪X∪Y := by
    ext v; simp [R,X,Y]; tauto
  have hWeq:W=R∪X∪Y∪D0 := by
    rw [←hSeq]
    ext v
    simp only [D0,mem_union,mem_inter]
    constructor
    · intro hv
      rcases mem_union.mp (hCover hv) with h|h
      · exact Or.inl h
      · exact Or.inr ⟨hv,h⟩
    · rintro (h|⟨h,_⟩); exact hSW h; exact h
  obtain ⟨L,hL,hReach⟩:=stripMulti_component_labels hb hs
  have hcap:=stripMulti_double_capacity D C pair (a:=a) (b:=c) hpair
  dsimp only at hcap; rw [hD] at hcap
  have hP:∀ v∈S,Pcap (col v)≤p := fun v hv=>hcap.1 _ (hcol v hv)
  have hPother:∀ v∈S,col v≠a→col v≠c→Pcap (col v)≤q :=
    fun v hv h1 h2=>hcap.2.2 _ (hcol v hv) h1 h2
  have hwr:=recolour_uniform_main col pair Q hac hSW hCover hSD hP hPother hcross hidentity hbounds.2.2.1 hqp hbounds.2.2.2.2
  change (∀ v∈R,recolourWeight A W R X X Q v=w v-((Y.filter (Q v)).card:ℤ) ∧ recolourWeight A W R X X Q v≤p) ∧
    (∀ v∈X,w v≤recolourWeight A W R X X Q v ∧ recolourWeight A W R X X Q v≤p) ∧
    (∀ v∈Y,recolourWeight A W R X X Q v=((X.filter (Q v)).card:ℤ) ∧ recolourWeight A W R X X Q v≤p) ∧
    (∀ v∈D0,0≤recolourWeight A W R X X Q v ∧ recolourWeight A W R X X Q v≤p) at hwr
  have hYrev:S.filter (fun v=>col v≠c∧col v≠a)=Y := by ext v; simp [Y,and_comm]
  have hYr:(S.filter (fun v=>col v≠c∧col v≠a)).card≤p+1-q := by rw [hYrev]; exact hbounds.2.2.1
  have hPor:∀ v∈S,col v≠c→col v≠a→Pcap (col v)≤q := fun v hv h1 h2=>hPother v hv h2 h1
  have hwx:=recolour_uniform_main col pair Q hac.symm hSW hCover hSD hP hPor hcross hidentity hYr hqp hbounds.2.2.2.2
  dsimp only at hwx
  rw [hYrev] at hwx
  change (∀ v∈X,recolourWeight A W X R R Q v=w v-((Y.filter (Q v)).card:ℤ) ∧ recolourWeight A W X R R Q v≤p) ∧
    (∀ v∈R,w v≤recolourWeight A W X R R Q v ∧ recolourWeight A W X R R Q v≤p) ∧
    (∀ v∈Y,recolourWeight A W X R R Q v=((R.filter (Q v)).card:ℤ) ∧ recolourWeight A W X R R Q v≤p) ∧
    (∀ v∈D0,0≤recolourWeight A W X R R Q v ∧ recolourWeight A W X R R Q v≤p) at hwx
  have hlocal:∀ v∈S,∀ u∈S,col v≠col u→Q v u→L v=L u := fun v hv u hu hne hq=>hL v (hSW hv) u (hSW hu) (hcross v hv u hu hne hq)
  have hLR:∀ v∈R,∀ u∈Y,Q v u→L v=L u := by
    intro v hv u hu hQ'
    exact hlocal v (hR hv) u (hY hu) (by rw [(mem_filter.mp hv).2]; exact Ne.symm (mem_filter.mp hu).2.1) hQ'
  have hLX:∀ v∈X,∀ u∈Y,Q v u→L v=L u := by
    intro v hv u hu hQ'
    exact hlocal v (hX hv) u (hY hu) (by rw [(mem_filter.mp hv).2]; exact Ne.symm (mem_filter.mp hu).2.2) hQ'
  have hsymR:∀ v∈R,∀ u∈Y,Q v u↔Q u v := fun v hv u hu=>hQ v (hSW (hR hv)) u (hSW (hY hu))
  have hsymX:∀ v∈X,∀ u∈Y,Q v u↔Q u v := fun v hv u hu=>hQ v (hSW (hX hv)) u (hSW (hY hu))
  have hLYR:∀ v∈Y,∀ u∈R,Q v u→L v=L u := fun v hv u hu h=>(hLR u hu v hv ((hsymR u hu v hv).mpr h)).symm
  have hLYX:∀ v∈Y,∀ u∈X,Q v u→L v=L u := fun v hv u hu h=>(hLX u hu v hv ((hsymX u hu v hv).mpr h)).symm
  have hYcap:∀ v∈Y,w v≤q := by
    intro v hv
    have hh:=multiWeight_add_partner D pair col Q v
    have hc':(Pcap (col v):ℤ)≤q := by exact_mod_cast hPother v (hY hv) (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2
    change w v+((D.filter (Q v)).card:ℤ)=(Pcap (col v):ℤ) at hh
    omega
  have hcapr:∀ v∈W,recolourWeight A W R X X Q v≤p := by
    intro v hv
    rw [hWeq] at hv
    rcases mem_union.mp hv with h|h
    · rcases mem_union.mp h with h'|h'
      · rcases mem_union.mp h' with h''|h''
        · exact (hwr.1 v h'').2
        · exact (hwr.2.1 v h'').2
      · exact (hwr.2.2.1 v h').2
    · exact (hwr.2.2.2 v h).2
  have hcapx:∀ v∈W,recolourWeight A W X R R Q v≤p := by
    intro v hv
    rw [hWeq] at hv
    rcases mem_union.mp hv with h|h
    · rcases mem_union.mp h with h'|h'
      · rcases mem_union.mp h' with h''|h''
        · exact (hwx.2.1 v h'').2
        · exact (hwx.1 v h'').2
      · exact (hwx.2.2.1 v h').2
    · exact (hwx.2.2.2 v h).2
  have hchosen:=recolour_choose_all (A:=A) (p:=p) (q:=q) R X Y D0 L Q w hRX hRY hXY hRD hXD hYD
  rw [←hWeq] at hchosen
  have hchosen':=hchosen hL hLR hLX hLYR hLYX hsymR hsymX hYcap
      (fun v hv=>(hwr.1 v hv).1.ge) (fun v hv=>(hwr.2.1 v hv).1)
      (fun v hv=>(hwr.2.2.1 v hv).1.ge) (fun v hv=>(hwr.2.2.2 v hv).1)
      (fun v hv=>(hwx.2.1 v hv).1) (fun v hv=>(hwx.1 v hv).1.ge)
      (fun v hv=>(hwx.2.2.1 v hv).1.ge) (fun v hv=>(hwx.2.2.2 v hv).1) hcapr hcapx
  dsimp only at hchosen'
  rw [←hSeq] at hchosen'
  obtain ⟨orient,B,hB,hXB,hRB,hBeq,hMissingX,hMissingR,hcap',hd'⟩:=hchosen'
  have ho : o {a,c}≤p := by rw [←hD]; exact card_le_card (filter_subset _ _)
  have hosum : ∑ B∈D.image pair,o B=p := by
    rw [←hD]
    simpa [o] using (sum_fiberwise_of_maps_to (fun v hv=>mem_image_of_mem pair hv) (fun _:Fin n=>(1:ℕ)))
  have hqeq : o {a,c}=p-q := by dsimp [q]; omega
  have hpen:=stripMulti_pair_penalty (D.image pair) o hmain hosum hqeq hqp hmax
  have hloss:q*Y.card≤penalty := by
    calc
      q*Y.card≤q*(2*(p-q)) := Nat.mul_le_mul_left q hbounds.2.2.2.1
      _=2*q*(p-q) := by ring
      _≤penalty := hpen.2
  have hDemand : ((p*(2*p+r):ℕ):ℤ)≤∑ v∈W,recolourWeight A W R X B Q v := by
    change ((p*(2*p+r)+penalty:ℕ):ℤ)≤∑ v∈S,w v at hdemand
    have hh:((q*Y.card:ℕ):ℤ)≤(penalty:ℤ) := by exact_mod_cast hloss
    push_cast at hdemand ⊢
    linarith only [hdemand,hh,hd']
  have hPa:=recolourAllowed_ok hs hQ hAQ hXB hRB
  have hKeep:=recolour_keep_allowed L orient col pair Q hSW hSD hL hQ hcross hoff hidentity hRB hXB hBeq hMissingX hMissingR
  exact strip_mixed_restrict_no L (recolourAllowed A W R X B Q) hp hr hr' hb hB hs hl hPa.1 hPa.2.1 hPa.2.2.1 hPa.2.2.2 hL hReach hKeep he hcap' hDemand
#print axioms stripMulti_actual_frame_no
end WindowStructure
