
import StripCentreHighLoss
open Finset GraphClassRows Classical
namespace WindowStructure
variable {n : ℕ}
theorem centre_far_exact {A : Fin n→Fin n→Bool} {W Y : Finset (Fin n)} {z : Fin n}
    (hs : ∀ x y,A x y=A y x) (hz : z∈W) (hzY : z∉Y) (hY : Y⊆W) :
    let N:=closedNbrW A W z
    let V:=(N\Y).erase z
    let T:=N∩Y
    let S:=W\N
    let FR:=S\Y
    let FX:=S∩Y
    let P:=stripNear A W
    (∑ v∈S,(nearOpposite A W (if v∈Y then W\Y else Y) v).card)=
      2*pairCount P FR FX+pairCount P T ((W\Y)\N)+pairCount P V (Y\N)+((Y\N).filter (P z)).card := by
  classical
  dsimp only
  let N:=closedNbrW A W z
  let Z:Finset (Fin n):={z}
  let V:=(N\Y).erase z
  let T:=N∩Y
  let S:=W\N
  let FR:=S\Y
  let FX:=S∩Y
  let P:=stripNear A W
  have hsym : ∀ x y,P x y↔P y x := fun x y=>⟨stripNear_symm hs,stripNear_symm hs⟩
  have hzN : z∈N := mem_filter.mpr ⟨hz,Or.inl rfl⟩
  have hN : N⊆W := filter_subset _ _
  have hFR : FR=(W\Y)\N := by
    ext v
    simp only [FR,S,mem_sdiff]
    tauto
  have hFX : FX=Y\N := by
    ext v
    simp only [FX,S,mem_inter,mem_sdiff]
    constructor
    · tauto
    · intro h; exact ⟨⟨hY h.1,h.2⟩,h.1⟩
  have hYR : Y=T∪FX := by
    rw [hFX]
    ext v
    simp only [T,mem_union,mem_inter,mem_sdiff]
    tauto
  have hYR' : W\Y=(Z∪V)∪FR := by
    rw [hFR]
    ext v
    simp only [Z,V,mem_union,mem_singleton,mem_erase,mem_sdiff]
    constructor
    · intro h
      by_cases hvz : v=z
      · exact Or.inl (Or.inl hvz)
      · by_cases hvN : v∈N
        · exact Or.inl (Or.inr ⟨hvz,hvN,h.2⟩)
        · exact Or.inr ⟨h,hvN⟩
    · intro h
      rcases h with (h|h)|h
      · subst v; exact ⟨hz,hzY⟩
      · exact ⟨hN h.2.1,h.2.2⟩
      · exact h.1
  have hTF : Disjoint T FX := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact (mem_sdiff.mp (mem_inter.mp hv').1).2 (mem_inter.mp hv).1
  have hZV : Disjoint Z V := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact (mem_erase.mp hv').1 (mem_singleton.mp hv)
  have hZVF : Disjoint (Z∪V) FR := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    have hvN := (mem_sdiff.mp (mem_sdiff.mp hv').1).2
    rcases mem_union.mp hv with h|h
    · have hh:=mem_singleton.mp h
      subst v; exact hvN hzN
    · exact hvN (mem_sdiff.mp (mem_erase.mp h).2).1
  have hsplit:=splitFinset_sum S Y (fun v=>(nearOpposite A W (if v∈Y then W\Y else Y) v).card)
  change (∑ v∈S,(nearOpposite A W (if v∈Y then W\Y else Y) v).card)=
    (∑ v∈FR,(nearOpposite A W (if v∈Y then W\Y else Y) v).card)+(∑ v∈FX,(nearOpposite A W (if v∈Y then W\Y else Y) v).card) at hsplit
  have h1 : (∑ v∈FR,(nearOpposite A W (if v∈Y then W\Y else Y) v).card)=pairCount P FR Y := by
    unfold pairCount
    apply sum_congr rfl
    intro v hv
    rw [ite_eq_right (mem_sdiff.mp hv).2]
    rfl
  have h2 : (∑ v∈FX,(nearOpposite A W (if v∈Y then W\Y else Y) v).card)=pairCount P FX (W\Y) := by
    unfold pairCount
    apply sum_congr rfl
    intro v hv
    rw [ite_eq_left (mem_inter.mp hv).2]
    rfl
  have h3 : pairCount P FR Y=pairCount P FR T+pairCount P FR FX := by
    rw [hYR,pairCount_target_union hTF]
  have h4 : pairCount P FX (W\Y)=pairCount P FX Z+pairCount P FX V+pairCount P FX FR := by
    rw [hYR',pairCount_target_union hZVF,pairCount_target_union hZV]
  have h5 : pairCount P FX Z=((Y\N).filter (P z)).card := by
    rw [pairCount_symm hsym,hFX]
    simp [Z,pairCount]
  change (∑ v∈S,(nearOpposite A W (if v∈Y then W\Y else Y) v).card)=
    2*pairCount P FR FX+pairCount P T ((W\Y)\N)+pairCount P V (Y\N)+((Y\N).filter (P z)).card
  rw [hsplit,h1,h2,h3,h4,h5,pairCount_symm hsym FR T,pairCount_symm hsym FX V,pairCount_symm hsym FX FR,←hFR,←hFX]
  omega
#print axioms centre_far_exact

theorem centre_far_pair_partition {A : Fin n→Fin n→Bool} {W U T : Finset (Fin n)} {z : Fin n}
    (hs : ∀ x y,A x y=A y x) (hU : U⊆W\closedNbrW A W z)
    (hT : T⊆W.erase z) (hz : z∈W) :
    let J:=inducedAdj A W
    let Q:=roots J z W
    let C:=comp J z
    pairCount (stripNear A W) U T=
      ∑ q∈Q,pairCount (stripNear A W) (U∩C q) (T∩C q) := by
  classical
  dsimp only
  let J:=inducedAdj A W
  let Q:=roots J z W
  let C:=comp J z
  let P:=stripNear A W
  have hUW : U⊆W := subset_trans hU sdiff_subset
  have hzU : z∉U := fun h=>(mem_sdiff.mp (hU h)).2 (mem_filter.mpr ⟨hz,Or.inl rfl⟩)
  have hp:=root_partition (A:=J) (b:=z) (S:=W) (T:=U) (inducedAdj_symm hs) hUW hzU
  dsimp only at hp
  change U=Q.biUnion (fun q=>U∩C q) ∧ (↑Q:Set (Fin n)).PairwiseDisjoint (fun q=>U∩C q) at hp
  unfold pairCount
  have hEq :
      (∑ v∈U,(T.filter (P v)).card)=∑ q∈Q,∑ v∈U∩C q,(T.filter (P v)).card := by
    rw [←sum_biUnion hp.2,←hp.1]
  rw [hEq]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro v hv
  congr 1
  ext w
  simp only [mem_filter,mem_inter]
  constructor
  · intro hh
    have hqw : q∈W := (mem_erase.mp (mem_filter.mp hq).1).2
    have hvC := (mem_inter.mp hv).2
    have hvFar := (mem_sdiff.mp (hU (mem_inter.mp hv).1)).2
    exact ⟨⟨hh.1,centre_far_near_component hs hqw hvC hvFar (hT hh.1) hh.2⟩,hh.2⟩
  · tauto

theorem centre_far_card_partition {A : Fin n→Fin n→Bool} {W T : Finset (Fin n)} {z : Fin n}
    (hs : ∀ x y,A x y=A y x) (hT : T⊆W) (hz : z∉T)
    (P : Fin n→Prop) :
    let J:=inducedAdj A W
    let Q:=roots J z W
    let C:=comp J z
    (T.filter P).card=∑ q∈Q,((T∩C q).filter P).card := by
  classical
  dsimp only
  have h:=root_partition (A:=inducedAdj A W) (b:=z) (S:=W) (T:=T.filter P) (inducedAdj_symm hs) (subset_trans (filter_subset _ _) hT) (fun h=>hz (mem_filter.mp h).1)
  dsimp only at h
  rw [h.1,card_biUnion h.2]
  apply sum_congr rfl
  intro q hq
  congr 1
  ext v
  simp only [mem_filter,mem_inter]
  tauto
#print axioms centre_far_pair_partition
#print axioms centre_far_card_partition


theorem centre_far_pair_bound {A : Fin n→Fin n→Bool} {W U T : Finset (Fin n)} {z : Fin n}
    (hs : ∀ x y,A x y=A y x) (hU : U⊆W\closedNbrW A W z)
    (hT : T⊆W.erase z) (hz : z∈W) :
    let Q:=roots (inducedAdj A W) z W
    let C:=comp (inducedAdj A W) z
    pairCount (stripNear A W) U T≤
      ∑ q∈Q,(U∩C q).card*(T∩C q).card := by
  classical
  dsimp only
  rw [centre_far_pair_partition hs hU hT hz]
  exact sum_le_sum (fun q hq=>pairCount_cap _ _ _)

theorem centre_far_two_global {A : Fin n→Fin n→Bool} {W Y : Finset (Fin n)} {z : Fin n}
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hz : z∈W) (hY : Y⊆W) :
    let N:=closedNbrW A W z
    ((Y\N).filter (stripNear A W z)).card≤(insideEdges A (W.erase z)).card := by
  classical
  dsimp only
  let N:=closedNbrW A W z
  let Q:=roots (inducedAdj A W) z W
  let C:=comp (inducedAdj A W) z
  have hzY : z∉Y\N := fun h=>(mem_sdiff.mp h).2 (mem_filter.mpr ⟨hz,Or.inl rfl⟩)
  have hh:=centre_far_card_partition (A:=A) (T:=Y\N) hs (subset_trans sdiff_subset hY) hzY (stripNear A W z)
  change ((Y\N).filter (stripNear A W z)).card=∑ q∈Q,(((Y\N)∩C q).filter (stripNear A W z)).card at hh
  rw [hh,←centre_component_edges hs]
  apply sum_le_sum
  intro q hq
  have he : (Y\N)∩C q=(C q\N)∩Y := by ext v; simp only [mem_sdiff,mem_inter]; tauto
  rw [he]
  exact centre_far_two_count hs hl hz (mem_erase.mp (mem_filter.mp hq).1).2
#print axioms centre_far_pair_bound
#print axioms centre_far_two_global


theorem stripG_superadd (a b : ℕ) : stripG a+stripG b≤stripG (a+b) := by
  have h:=stripG_gap a b
  by_cases hodd : a%2=1 ∧ b%2=1
  · rw [ite_eq_left hodd] at h
    have hpos : 1≤a*b := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  · rw [ite_eq_right hodd,Nat.add_zero] at h
    omega

theorem stripG_sum {ι : Type*} (S : Finset ι) (e : ι→ℕ) :
    ∑ q∈S,stripG (e q)≤stripG (∑ q∈S,e q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [stripG]
  | @insert q S hq ih =>
    rw [sum_insert hq,sum_insert hq]
    exact (Nat.add_le_add_left ih _).trans (stripG_superadd _ _)

theorem centre_comp_four_card {A : Fin n→Fin n→Bool} {W Y : Finset (Fin n)} {z q : Fin n}
    (hq : q∈W) :
    let N:=closedNbrW A W z
    let C:=comp (inducedAdj A W) z q
    let V:=(N\Y).erase z
    let T:=N∩Y
    let S:=W\N
    let FR:=S\Y
    let FX:=S∩Y
    ((FR∩C).card+(FX∩C).card)+((V∩C).card+(T∩C).card)=C.card := by
  classical
  dsimp only
  let N:=closedNbrW A W z
  let C:=comp (inducedAdj A W) z q
  let V:=(N\Y).erase z
  let T:=N∩Y
  let S:=W\N
  let FR:=S\Y
  let FX:=S∩Y
  have hC:=inducedComp_subset (z:=z) (A:=A) hq
  have hFR : FR∩C=(C\N)\Y := by
    ext v
    simp only [FR,S,mem_inter,mem_sdiff]
    constructor
    · tauto
    · intro h
      exact ⟨⟨⟨(mem_erase.mp (hC h.1.1)).2,h.1.2⟩,h.2⟩,h.1.1⟩
  have hFX : FX∩C=(C\N)∩Y := by
    ext v
    simp only [FX,S,mem_inter,mem_sdiff]
    constructor
    · tauto
    · intro h
      exact ⟨⟨⟨(mem_erase.mp (hC h.1.1)).2,h.1.2⟩,h.2⟩,h.1.1⟩
  have hV : V∩C=(C∩N)\Y := by
    ext v
    simp only [V,mem_erase,mem_sdiff,mem_inter]
    constructor
    · tauto
    · intro h
      exact ⟨⟨(mem_erase.mp (hC h.1.1)).1,h.1.2,h.2⟩,h.1.1⟩
  have hT : T∩C=(C∩N)∩Y := by
    ext v
    simp only [T,mem_inter]
    tauto
  rw [hFR,hFX,hV,hT,splitFinset_card,splitFinset_card,splitFinset_card]
#print axioms stripG_sum
#print axioms centre_comp_four_card


theorem centre_far_supply {A : Fin n→Fin n→Bool} {W Y : Finset (Fin n)} {z : Fin n}
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hz : z∈W) (hzY : z∉Y) (hY : Y⊆W) :
    let N:=closedNbrW A W z
    let V:=(N\Y).erase z
    let T:=N∩Y
    let S:=W\N
    let FR:=S\Y
    let FX:=S∩Y
    let P:=stripNear A W
    let Q:=roots (inducedAdj A W) z W
    let C:=comp (inducedAdj A W) z
    let α:=fun q=>(FR∩C q).card
    let κ:=fun q=>(FX∩C q).card
    let kR:=fun q=>(V∩C q).card
    let kX:=fun q=>(T∩C q).card
    let e:=(insideEdges A (W.erase z)).card
    let F:=∑ v∈S,(nearOpposite A W (if v∈Y then W\Y else Y) v).card
    let K:=((Y\N).filter (P z)).card
    let A0:=pairCount P T ((W\Y)\N)
    let C0:=pairCount P V (Y\N)
    F+C0≤K+∑ q∈Q,2*(α q+kR q)*(κ q+kX q) ∧
    F+A0≤K+∑ q∈Q,2*(α q+kR q)*(κ q+kX q) ∧
    F+C0≤A0+stripG e+e := by
  classical
  dsimp only
  let N:=closedNbrW A W z
  let V:=(N\Y).erase z
  let T:=N∩Y
  let S:=W\N
  let FR:=S\Y
  let FX:=S∩Y
  let P:=stripNear A W
  let Q:=roots (inducedAdj A W) z W
  let C:=comp (inducedAdj A W) z
  let α:=fun q=>(FR∩C q).card
  let κ:=fun q=>(FX∩C q).card
  let kR:=fun q=>(V∩C q).card
  let kX:=fun q=>(T∩C q).card
  let e:=(insideEdges A (W.erase z)).card
  let ei:=fun q=>(insideEdges A (C q)).card
  let F:=∑ v∈S,(nearOpposite A W (if v∈Y then W\Y else Y) v).card
  let K:=((Y\N).filter (P z)).card
  let A0:=pairCount P T ((W\Y)\N)
  let C0:=pairCount P V (Y\N)
  let B0:=pairCount P FR FX
  have hN : N⊆W := filter_subset _ _
  have hzN : z∈N := mem_filter.mpr ⟨hz,Or.inl rfl⟩
  have hsP : ∀ x y,P x y↔P y x := fun x y=>⟨stripNear_symm hs,stripNear_symm hs⟩
  have hFR : FR=(W\Y)\N := by ext v; simp only [FR,S,mem_sdiff]; tauto
  have hFX : FX=Y\N := by
    ext v
    simp only [FX,S,mem_inter,mem_sdiff]
    constructor
    · tauto
    · intro h; exact ⟨⟨hY h.1,h.2⟩,h.1⟩
  have hFRS : FR⊆S := sdiff_subset
  have hFXS : FX⊆S := inter_subset_left
  have hFXW : FX⊆W.erase z := by
    intro v hv
    obtain ⟨hvW,hvN⟩:=mem_sdiff.mp (hFXS hv)
    exact mem_erase.mpr ⟨fun h=>hvN (h.symm ▸ hzN),hvW⟩
  have hTW : T⊆W.erase z := by
    intro v hv
    exact mem_erase.mpr ⟨fun h=>hzY (h ▸ (mem_inter.mp hv).2),hN (mem_inter.mp hv).1⟩
  have hVW : V⊆W.erase z := by
    intro v hv
    exact mem_erase.mpr ⟨(mem_erase.mp hv).1,hN (mem_sdiff.mp (mem_erase.mp hv).2).1⟩
  have hB:=centre_far_pair_bound hs hFRS hFXW hz
  change B0≤∑ q∈Q,α q*κ q at hB
  have hA:=centre_far_pair_bound hs hFRS hTW hz
  change pairCount P FR T≤∑ q∈Q,α q*kX q at hA
  rw [pairCount_symm hsP FR T,hFR] at hA
  change A0≤∑ q∈Q,α q*kX q at hA
  have hC:=centre_far_pair_bound hs hFXS hVW hz
  change pairCount P FX V≤∑ q∈Q,κ q*kR q at hC
  rw [pairCount_symm hsP FX V,hFX] at hC
  change C0≤∑ q∈Q,κ q*kR q at hC
  have hF:=centre_far_exact hs hz hzY hY
  change F=2*B0+A0+C0+K at hF
  have hK:=centre_far_two_global hs hl hz hY
  change K≤e at hK
  have hE:=centre_component_edges (W:=W) (z:=z) hs
  change ∑ q∈Q,ei q=e at hE
  have hprod1 : (∑ q∈Q,(2*(α q*κ q)+α q*kX q+2*(κ q*kR q)))≤
      ∑ q∈Q,2*(α q+kR q)*(κ q+kX q) := by
    apply sum_le_sum
    intro q hq
    nlinarith
  have hprod2 : (∑ q∈Q,(2*(α q*κ q)+2*(α q*kX q)+κ q*kR q))≤
      ∑ q∈Q,2*(α q+kR q)*(κ q+kX q) := by
    apply sum_le_sum
    intro q hq
    nlinarith
  have hprod3 : (∑ q∈Q,(2*(α q*κ q)+2*(κ q*kR q)))≤∑ q∈Q,stripG (ei q) := by
    apply sum_le_sum
    intro q hq
    have hsize:=centre_comp_four_card (Y:=Y) (z:=z) (A:=A) (mem_erase.mp (mem_filter.mp hq).1).2
    change (α q+κ q)+(kR q+kX q)=(C q).card at hsize
    have he:=centre_component_size hs hl hq
    change (C q).card≤ei q+1 at he
    have hp:=stripG_prod (a:=α q+kR q) (b:=κ q) (e:=ei q) (by omega)
    nlinarith only [hp]
  simp only [sum_add_distrib,←mul_sum] at hprod1 hprod2 hprod3
  have hG:=stripG_sum Q ei
  rw [hE] at hG
  change F+C0≤K+(∑ q∈Q,2*(α q+kR q)*(κ q+kX q)) ∧ F+A0≤K+(∑ q∈Q,2*(α q+kR q)*(κ q+kX q)) ∧ F+C0≤A0+stripG e+e
  exact ⟨by omega,by omega,by omega⟩
#print axioms centre_far_supply


theorem actual_centre_lemma2 {A B : Fin n→Fin n→Bool} {W X R : Finset (Fin n)} {z : Fin n} {p : ℕ}
    (hsA : ∀ x y,A x y=A y x) (hlA : ∀ x,A x x=false)
    (hsB : ∀ x y,B x y=B y x) (hlB : ∀ x,B x x=false)
    (hdis : ∀ x y,A x y=true → B x y=false)
    (hz : z∈W) (hX : X⊆W)
    (hcap : ∀ v∈W,stripVertexWeight A B W X R v≤p) :
    let Y:=if z∈X then W\X else X
    let N:=closedNbrW A W z
    let a:ℤ:=(N\Y).card
    let c:ℤ:=(N∩Y).card
    let e:ℤ:=(insideEdges A (W.erase z)).card
    a≥p → c<p →
    ∑ v∈W,stripVertexWeight A B W X R v≤
      p*(a+c)-(c*(a-p)-c*(c-1)+(a-1)*(p-c)-e)+(stripG (insideEdges A (W.erase z)).card:ℤ) := by
  classical
  dsimp only
  let Y:=if z∈X then W\X else X
  let N:=closedNbrW A W z
  let V:=(N\Y).erase z
  let T:=N∩Y
  let S:=W\N
  let a:ℤ:=(N\Y).card
  let c:ℤ:=T.card
  let e:ℤ:=(insideEdges A (W.erase z)).card
  let P:=stripNear A W
  let F:ℤ:=∑ v∈S,((nearOpposite A W (if v∈Y then W\Y else Y) v).card:ℤ)
  let A0:ℤ:=pairCount P T ((W\Y)\N)
  let C0:ℤ:=pairCount P V (Y\N)
  let g:ℤ:=stripG (insideEdges A (W.erase z)).card
  have hY : Y⊆W := by
    dsimp [Y]; split <;> first | exact sdiff_subset | exact hX
  have hzY : z∉Y := by
    dsimp [Y]; split <;> simp_all
  have hflip : ∀ v∈W,(if v∈X then W\X else X)=(if v∈Y then W\Y else Y) := by
    intro v hv
    by_cases h : z∈X
    · simp only [Y,ite_eq_left h]
      exact (centre_flip_opposite hX hv).symm
    · simp only [Y,ite_eq_right h]
  intro ha hc
  have hL:=(centre_high_loss_actual hsA hlA hsB hlB hdis hz hzY hY hflip hcap).2.2
  change c<p→(p:ℤ)≤a→∑ v∈W,stripVertexWeight A B W X R v≤
    p*(a+c)+F-(c*(a-p)-c*(c-1)+(a-1)*(p-c)+A0-C0) at hL
  have hL' := hL hc ha
  have hS:=(centre_far_supply hsA hlA hz hzY hY).2.2
  have hF : F+C0≤A0+g+e := by
    change (∑ v∈S,((nearOpposite A W (if v∈Y then W\Y else Y) v).card:ℤ))+(pairCount P V (Y\N):ℤ)≤
      (pairCount P T ((W\Y)\N):ℤ)+(stripG (insideEdges A (W.erase z)).card:ℤ)+((insideEdges A (W.erase z)).card:ℤ)
    exact_mod_cast hS
  change ∑ v∈W,stripVertexWeight A B W X R v≤p*(a+c)-(c*(a-p)-c*(c-1)+(a-1)*(p-c)-e)+g
  linarith only [hL',hF]
#print axioms actual_centre_lemma2


theorem mono_component_meets_neighbourhood {A : Fin n→Fin n→Bool} {W Y : Finset (Fin n)} {z q : Fin n}
    (hs : ∀ x y,A x y=A y x)
    (hq : q∈roots (inducedAdj A W) z W)
    (hmix : ∀ v∈W,∃ y∈Y,ReachWithin A W v y)
    (hmono : (comp (inducedAdj A W) z q∩Y).card=0) :
    1≤(comp (inducedAdj A W) z q∩closedNbrW A W z).card := by
  classical
  let C:=comp (inducedAdj A W) z q
  let N:=closedNbrW A W z
  obtain ⟨hqz,hqw⟩:=mem_erase.mp (mem_filter.mp hq).1
  have hqC : q∈C := comp_mem.mpr ⟨hqz,Relation.ReflTransGen.refl⟩
  by_contra! h
  change (C∩N).card<1 at h
  have hn : ∀ v∈C,v∉N := by
    intro v hv hvN
    have hh:=card_pos.mpr ⟨v,mem_inter.mpr ⟨hv,hvN⟩⟩
    omega
  obtain ⟨y,hy,hry⟩:=hmix q hqw
  have hyC : y∈C := by
    clear hy
    unfold ReachWithin at hry
    induction hry with
    | refl => exact hqC
    | @tail v w hpath hstep ih =>
      obtain ⟨hvW,hwW,hvw⟩:=hstep
      have hwz : w≠z := by
        intro he
        subst w
        exact hn v ih (mem_filter.mpr ⟨hvW,Or.inr (by rw [hs]; exact hvw)⟩)
      exact comp_mem.mpr ⟨hwz,component_neighbor (comp_mem.mp ih).2 (comp_mem.mp ih).1 hwz (inducedAdj_true.mpr ⟨hvW,hwW,hvw⟩)⟩
  have hpos := card_pos.mpr ⟨y,mem_inter.mpr ⟨hyC,hy⟩⟩
  change (C∩Y).card=0 at hmono
  omega

theorem strip_factor_merge {ι : Type*} (Q : Finset ι) (a c e : ι→ℕ)
    (hlocal : ∀ q∈Q,1≤c q ∧ a q+c q≤e q+1) :
    ∃ A C : ℕ, (∑ q∈Q,a q)≤A ∧ 1≤C ∧ A+C=(∑ q∈Q,e q)+1 ∧
      (∑ q∈Q,2*a q*c q)≤2*A*C := by
  classical
  let A:=∑ q∈Q,a q
  let C:=1+∑ q∈Q,(c q-1)
  have hsize : A+C≤(∑ q∈Q,e q)+1 := by
    have h := sum_le_sum (fun q hq=>show a q+(c q-1)≤e q by have hh:=hlocal q hq; omega)
    rw [sum_add_distrib] at h
    dsimp [A,C]; omega
  have hC : 1≤C := by dsimp [C]; omega
  let C':=(∑ q∈Q,e q)+1-A
  have hCC : C≤C' := by dsimp [C']; omega
  have hcx : ∀ q∈Q,c q≤C := by
    intro q hq
    have h:=single_le_sum (f:=fun i=>c i-1) (fun i hi=>Nat.zero_le _) hq
    have hc:=(hlocal q hq).1
    dsimp [C]; omega
  have hp : (∑ q∈Q,2*a q*c q)≤2*A*C := by
    calc
      _≤∑ q∈Q,2*a q*C := sum_le_sum (fun q hq=>Nat.mul_le_mul_left _ (hcx q hq))
      _=2*A*C := by rw [←sum_mul,←mul_sum]
  refine ⟨A,C',le_rfl,by omega,by dsimp [C']; omega,?_⟩
  exact hp.trans (Nat.mul_le_mul_left _ hCC)
#print axioms mono_component_meets_neighbourhood
#print axioms strip_factor_merge


theorem centre_factor_supply {A : Fin n→Fin n→Bool} {W Y : Finset (Fin n)} {z : Fin n}
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hz : z∈W) (hmix : ∀ v∈W,∃ y∈Y,ReachWithin A W v y) :
    let N:=closedNbrW A W z
    let V:=(N\Y).erase z
    let T:=N∩Y
    let S:=W\N
    let FR:=S\Y
    let FX:=S∩Y
    let Q:=roots (inducedAdj A W) z W
    let C:=comp (inducedAdj A W) z
    let α:=fun q=>(FR∩C q).card
    let κ:=fun q=>(FX∩C q).card
    let kR:=fun q=>(V∩C q).card
    let kX:=fun q=>(T∩C q).card
    let e:=(insideEdges A (W.erase z)).card
    ∃ a₂ c₂ : ℕ, FR.card≤a₂ ∧ 1≤c₂ ∧ a₂+c₂=e+1 ∧
      (∑ q∈Q,2*(α q+kR q)*(κ q+kX q))≤2*a₂*c₂ := by
  classical
  dsimp only
  let N:=closedNbrW A W z
  let V:=(N\Y).erase z
  let T:=N∩Y
  let S:=W\N
  let FR:=S\Y
  let FX:=S∩Y
  let Q:=roots (inducedAdj A W) z W
  let C:=comp (inducedAdj A W) z
  let α:=fun q=>(FR∩C q).card
  let κ:=fun q=>(FX∩C q).card
  let kR:=fun q=>(V∩C q).card
  let kX:=fun q=>(T∩C q).card
  let e:=(insideEdges A (W.erase z)).card
  let ei:=fun q=>(insideEdges A (C q)).card
  let a:=fun q=>α q+kR q-(if κ q+kX q=0 then 1 else 0)
  let c:=fun q=>max 1 (κ q+kX q)
  have hN : N⊆W := filter_subset _ _
  have hzN : z∈N := mem_filter.mpr ⟨hz,Or.inl rfl⟩
  have hE:=centre_component_edges (W:=W) (z:=z) hs
  change ∑ q∈Q,ei q=e at hE
  have hlocal : ∀ q∈Q, α q≤a q ∧ 1≤c q ∧ a q+c q≤ei q+1 ∧
      2*(α q+kR q)*(κ q+kX q)≤2*a q*c q := by
    intro q hq
    have hqw:=(mem_erase.mp (mem_filter.mp hq).1).2
    have hC:=inducedComp_subset (A:=A) (W:=W) (z:=z) hqw
    have hsize:=centre_comp_four_card (Y:=Y) (z:=z) (A:=A) hqw
    change (α q+κ q)+(kR q+kX q)=(C q).card at hsize
    have he:=centre_component_size hs hl hq
    change (C q).card≤ei q+1 at he
    by_cases hmono : κ q+kX q=0
    · have hmonoY : (C q∩Y).card=0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨hvC,hvY⟩:=mem_inter.mp hv
        by_cases hvN : v∈N
        · have hvT : v∈T∩C q := mem_inter.mpr ⟨mem_inter.mpr ⟨hvN,hvY⟩,hvC⟩
          have hpos : 0<kX q := card_pos.mpr ⟨v,hvT⟩
          omega
        · have hvFX : v∈FX∩C q := mem_inter.mpr ⟨mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_erase.mp (hC hvC)).2,hvN⟩,hvY⟩,hvC⟩
          have hpos : 0<κ q := card_pos.mpr ⟨v,hvFX⟩
          omega
      have hm:=mono_component_meets_neighbourhood hs hq hmix hmonoY
      obtain ⟨v,hv⟩:=card_pos.mp (show 0<(C q∩N).card from hm)
      obtain ⟨hvC,hvN⟩:=mem_inter.mp hv
      have hvY : v∉Y := by
        intro h
        have hpos:=card_pos.mpr ⟨v,mem_inter.mpr ⟨hvC,h⟩⟩
        omega
      have hvV : v∈V∩C q := mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (hC hvC)).1,mem_sdiff.mpr ⟨hvN,hvY⟩⟩,hvC⟩
      have hR : 0<kR q := card_pos.mpr ⟨v,hvV⟩
      dsimp [a,c]
      rw [ite_eq_left hmono,hmono,Nat.max_eq_left (by decide : 0≤1),Nat.mul_zero]
      omega
    · have hpos : 1≤κ q+kX q := by omega
      dsimp [a,c]
      rw [ite_eq_right hmono,Nat.sub_zero,max_eq_right hpos]
      omega
  obtain ⟨A2,C2,hA,hC,hAC,hprod⟩:=strip_factor_merge Q a c ei (fun q hq=>⟨(hlocal q hq).2.1,(hlocal q hq).2.2.1⟩)
  have hα := centre_root_card_sum (A:=A) (W:=W) (T:=FR) (z:=z) hs (subset_trans sdiff_subset sdiff_subset) (fun h=>(mem_sdiff.mp (mem_sdiff.mp h).1).2 hzN)
  change ∑ q∈Q,α q=FR.card at hα
  have haα : ∑ q∈Q,α q≤∑ q∈Q,a q := sum_le_sum (fun q hq=>(hlocal q hq).1)
  rw [hα] at haα
  have hp : (∑ q∈Q,2*(α q+kR q)*(κ q+kX q))≤∑ q∈Q,2*a q*c q := sum_le_sum (fun q hq=>(hlocal q hq).2.2.2)
  rw [hE] at hAC
  exact ⟨A2,C2,haα.trans hA,hC,hAC,hp.trans hprod⟩
#print axioms centre_factor_supply


theorem centre_beta_far_bound {A B : Fin n→Fin n→Bool} {W X R : Finset (Fin n)} {z : Fin n} {p : ℕ}
    (hsA : ∀ x y,A x y=A y x) (hsB : ∀ x y,B x y=B y x)
    (hlB : ∀ x,B x x=false) (hdis : ∀ x y,A x y=true → B x y=false)
    (hXR : Disjoint X R) (hz : z∈W)
    (hcap : stripVertexWeight A B W X R z≤p) :
    let Y:=if z∈X then W\X else X
    let N:=closedNbrW A W z
    let S:=W\N
    let FR:=S\Y
    (N∩Y).card≤p+FR.card := by
  classical
  dsimp only
  let Y:=if z∈X then W\X else X
  let N:=closedNbrW A W z
  let S:=W\N
  let FR:=S\Y
  let K:=(Y\N).filter (stripNear A W z)
  have hzO : (if z∈X then W\X else X)=Y := rfl
  have hSub : stripAllowedSet A B W X R z⊆FR∪K := by
    intro v hv
    have hvS := centre_allowed_outside hdis hlB hv
    by_cases hvY : v∈Y
    · have hvP := (mem_filter.mp hv).2
      have hvN : v∉N := (mem_sdiff.mp hvS).2
      have hNear : stripNear A W z v := by
        by_cases hzX : z∈X
        · have hvY' : v∈W\X := by simpa [Y,hzX] using hvY
          have hh:=stripAllowed_cross_twohop hXR hdis hlB hzX (mem_sdiff.mp hvY').2 hvP
          exact Or.inr (Or.inr hh)
        · have hvX : v∈X := by simpa [Y,hzX] using hvY
          have hvP' := (stripAllowed_symmetric hsA hsB z v).mp hvP
          have hh:=stripAllowed_cross_twohop hXR hdis hlB hvX hzX hvP'
          exact stripNear_symm hsA (Or.inr (Or.inr hh))
      exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvY,hvN⟩,hNear⟩))
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hvS,hvY⟩))
  have hcard := (card_le_card hSub).trans (card_union_le FR K)
  have hEq:=centre_center_count (B:=B) (R:=R) hsA hz hzO
  simp only [pairCount,sum_singleton] at hEq
  change stripVertexWeight A B W X R z+(stripAllowedSet A B W X R z).card=(((Y∩N).card+K.card:ℕ):ℤ) at hEq
  rw [inter_comm Y N] at hEq
  push_cast at hEq
  change (N∩Y).card≤p+FR.card
  zify at hcard ⊢
  omega
#print axioms centre_beta_far_bound


theorem actual_centre_lemma1 {A B : Fin n→Fin n→Bool} {W X R : Finset (Fin n)} {z : Fin n} {p : ℕ}
    (hsA : ∀ x y,A x y=A y x) (hlA : ∀ x,A x x=false)
    (hsB : ∀ x y,B x y=B y x) (hlB : ∀ x,B x x=false)
    (hdis : ∀ x y,A x y=true → B x y=false)
    (hXR : Disjoint X R) (hz : z∈W) (hX : X⊆W)
    (hmix : ∀ v∈W,(∃ y∈X,ReachWithin A W v y) ∧ ∃ y∈W\X,ReachWithin A W v y)
    (hcap : ∀ v∈W,stripVertexWeight A B W X R v≤p) :
    let Y:=if z∈X then W\X else X
    let N:=closedNbrW A W z
    let a:ℤ:=(N\Y).card
    let c:ℤ:=(N∩Y).card
    let β:=c-p
    let e:=(insideEdges A (W.erase z)).card
    p≤c →
    ∃ a₂ c₂ : ℕ, β≤a₂ ∧ 1≤c₂ ∧ a₂+c₂=e+1 ∧
      ∑ v∈W,stripVertexWeight A B W X R v≤
        p*(a+c)-β-(if p≤a then max 0 (c*(a-p)-c*(c-1)-(a-1)*β)
          else c*(p-a)+max 0 ((a-1)*(β-a+2)))+2*(a₂:ℤ)*c₂ := by
  classical
  dsimp only
  let Y:=if z∈X then W\X else X
  let N:=closedNbrW A W z
  let V:=(N\Y).erase z
  let T:=N∩Y
  let S:=W\N
  let FR:=S\Y
  let FX:=S∩Y
  let Q:=roots (inducedAdj A W) z W
  let C:=comp (inducedAdj A W) z
  let α:=fun q=>(FR∩C q).card
  let κ:=fun q=>(FX∩C q).card
  let kR:=fun q=>(V∩C q).card
  let kX:=fun q=>(T∩C q).card
  let a:ℤ:=(N\Y).card
  let c:ℤ:=T.card
  let β:=c-p
  let e:=(insideEdges A (W.erase z)).card
  let P:=stripNear A W
  let F:ℤ:=∑ v∈S,((nearOpposite A W (if v∈Y then W\Y else Y) v).card:ℤ)
  let A0:ℤ:=pairCount P T ((W\Y)\N)
  let C0:ℤ:=pairCount P V (Y\N)
  let K:ℤ:=((Y\N).filter (P z)).card
  let M:ℕ:=∑ q∈Q,2*(α q+kR q)*(κ q+kX q)
  have hY : Y⊆W := by
    dsimp [Y]; split <;> first | exact sdiff_subset | exact hX
  have hzY : z∉Y := by
    dsimp [Y]; split <;> simp_all
  have hflip : ∀ v∈W,(if v∈X then W\X else X)=(if v∈Y then W\Y else Y) := by
    intro v hv
    by_cases h : z∈X
    · simp only [Y,ite_eq_left h]
      exact (centre_flip_opposite hX hv).symm
    · simp only [Y,ite_eq_right h]
  have hmixY : ∀ v∈W,∃ y∈Y,ReachWithin A W v y := by
    intro v hv
    dsimp [Y]; split
    · exact (hmix v hv).2
    · exact (hmix v hv).1
  intro hc
  change (p:ℤ)≤c at hc
  have hβ:=centre_beta_far_bound hsA hsB hlB hdis hXR hz (hcap z hz)
  change T.card≤p+FR.card at hβ
  obtain ⟨a₂,c₂,ha₂,hc₂,hac,hbound⟩:=centre_factor_supply hsA hlA hz hmixY
  change FR.card≤a₂ at ha₂
  change a₂+c₂=e+1 at hac
  change M≤2*a₂*c₂ at hbound
  have hβ' : β≤(a₂:ℤ) := by
    have hh:=hβ.trans (Nat.add_le_add_left ha₂ p)
    change c-p≤(a₂:ℤ)
    exact (sub_le_iff_le_add).mpr (by norm_cast; omega)
  obtain ⟨hL1,hL2,_⟩:=centre_high_loss_actual hsA hlA hsB hlB hdis hz hzY hY hflip hcap
  change (p:ℤ)≤c→(p:ℤ)≤a→∑ v∈W,stripVertexWeight A B W X R v≤
    p*(a+c)+F-(β+K+max 0 (c*(a-p)-c*(c-1)-(a-1)*β)-C0) at hL1
  change (p:ℤ)≤c→a<p→∑ v∈W,stripVertexWeight A B W X R v≤
    p*(a+c)+F-(β+K+c*(p-a)+max 0 ((a-1)*(β-a+2))-A0) at hL2
  obtain ⟨hS1,hS2,_⟩:=centre_far_supply hsA hlA hz hzY hY
  have hS1' : F+C0≤K+M := by
    change (∑ v∈S,((nearOpposite A W (if v∈Y then W\Y else Y) v).card:ℤ))+(pairCount P V (Y\N):ℤ)≤(((Y\N).filter (P z)).card:ℤ)+(M:ℤ)
    exact_mod_cast hS1
  have hS2' : F+A0≤K+M := by
    change (∑ v∈S,((nearOpposite A W (if v∈Y then W\Y else Y) v).card:ℤ))+(pairCount P T ((W\Y)\N):ℤ)≤(((Y\N).filter (P z)).card:ℤ)+(M:ℤ)
    exact_mod_cast hS2
  have hM : (M:ℤ)≤2*(a₂:ℤ)*c₂ := by exact_mod_cast hbound
  refine ⟨a₂,c₂,hβ',hc₂,hac,?_⟩
  change ∑ v∈W,stripVertexWeight A B W X R v≤p*(a+c)-β-(if (p:ℤ)≤a then max 0 (c*(a-p)-c*(c-1)-(a-1)*β) else c*(p-a)+max 0 ((a-1)*(β-a+2)))+2*(a₂:ℤ)*c₂
  by_cases ha : (p:ℤ)≤a
  · rw [ite_eq_left ha]
    have h:=hL1 hc ha
    linarith only [hS1',h,hM]
  · rw [ite_eq_right ha]
    have h:=hL2 hc (by omega)
    linarith only [hS2',h,hM]
#print axioms actual_centre_lemma1

end WindowStructure
