
import StripCentreActualPrep
open Finset GraphClassRows Classical
namespace WindowStructure
variable {n : ℕ}
theorem splitFinset_card {ι : Type*} [DecidableEq ι] (C X : Finset ι) :
    (C\X).card+(C∩X).card=C.card := by
  have hd : Disjoint (C\X) (C∩X) := by
    rw [Finset.disjoint_left]
    intro v hv hx
    exact (mem_sdiff.mp hv).2 (mem_inter.mp hx).2
  rw [←card_union_of_disjoint hd]
  congr 1
  ext v
  simp only [mem_union,mem_sdiff,mem_inter]
  tauto
theorem splitFinset_sum {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] (C X : Finset ι) (f : ι→M) :
    ∑ v∈C,f v=(∑ v∈C\X,f v)+(∑ v∈C∩X,f v) := by
  have hd : Disjoint (C\X) (C∩X) := by
    rw [Finset.disjoint_left]
    intro v hv hx
    exact (mem_sdiff.mp hv).2 (mem_inter.mp hx).2
  have hu : (C\X)∪(C∩X)=C := by
    ext v
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  rw [←sum_union hd,hu]

theorem min_credit (p a b δ : ℕ) (hδ : p-a≤δ) :
    min p (a+b)≤min p a+min δ b := by
  by_cases h : p≤a
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (Nat.le_add_right _ _)
  · have ha : a≤p := by omega
    rw [min_eq_right ha]
    have h1:=min_le_left p (a+b)
    have h2:=min_le_right p (a+b)
    rcases le_total δ b with h|h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega

theorem weight_le_near {A B : Fin n→Fin n→Bool} {W X R : Finset (Fin n)} {v : Fin n} :
    stripVertexWeight A B W X R v≤
      ((nearOpposite A W (if v∈X then W\X else X) v).card:ℤ) := by
  unfold stripVertexWeight
  omega

theorem centre_comp_target_card {C N W X : Finset (Fin n)} (hc : C⊆W) :
    ( (W\X)∩C).card=( (C\N)\X).card+((C∩N)\X).card ∧
    (X∩C).card=((C\N)∩X).card+((C∩N)∩X).card := by
  have h1 : (W\X)∩C=C\X := by
    ext v
    simp only [mem_inter,mem_sdiff]
    constructor
    · tauto
    · intro h; exact ⟨⟨hc h.1,h.2⟩,h.1⟩
  have h2 : (C\X)\N=(C\N)\X := by ext v; simp only [mem_sdiff]; tauto
  have h3 : (C\X)∩N=(C∩N)\X := by ext v; simp only [mem_sdiff,mem_inter]; tauto
  have h4 : (C∩X)\N=(C\N)∩X := by ext v; simp only [mem_sdiff,mem_inter]; tauto
  have h5 : (C∩X)∩N=(C∩N)∩X := by ext v; simp only [mem_inter]; tauto
  constructor
  · rw [h1,←h2,←h3,splitFinset_card]
  · rw [inter_comm X C,←h4,←h5,splitFinset_card]

theorem centre_comp_far_card {C N W X : Finset (Fin n)} (hc : C⊆W) :
    ((W\X)∩(C\N)).card=((C\N)\X).card ∧
      (X∩(C\N)).card=((C\N)∩X).card := by
  constructor
  · congr 1
    ext v
    simp only [mem_sdiff,mem_inter]
    constructor
    · tauto
    · intro h; exact ⟨⟨hc h.1.1,h.2⟩,h.1⟩
  · rw [inter_comm]
#print axioms splitFinset_card
#print axioms splitFinset_sum
#print axioms min_credit
#print axioms centre_comp_target_card
#print axioms centre_comp_far_card

theorem centre_local_weight {A : Fin n→Fin n→Bool} {W X : Finset (Fin n)} {z q : Fin n}
    {p : ℕ} (weight : Fin n→ℤ)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hX : X⊆W) (hz : z∈W) (hzX : z∉X) (hq : q∈roots (inducedAdj A W) z W)
    (hcap : ∀ v∈W,weight v≤p)
    (hNear : ∀ v∈W,weight v≤((nearOpposite A W (if v∈X then W\X else X) v).card:ℤ)) :
    let C:=comp (inducedAdj A W) z q
    let N:=closedNbrW A W z
    let a:=(N\X).card
    let c:=(N∩X).card
    let δ:=max (p-a) (p-c)
    let e:=(insideEdges A C).card
    (∑ v∈C,weight v)≤
      (( ((C∩N)\X).card*min p c+((C∩N)∩X).card*min p a+stripG e+min δ e : ℕ):ℤ) := by
  classical
  dsimp only
  let C:=comp (inducedAdj A W) z q
  let N:=closedNbrW A W z
  let F:=C\N
  let K:=C∩N
  let a:=(N\X).card
  let c:=(N∩X).card
  let δ:=max (p-a) (p-c)
  let e:=(insideEdges A C).card
  let α:=(F\X).card
  let κ:=(F∩X).card
  let r:=(K\X).card
  let x:=(K∩X).card
  let U:=(F∩X).filter fun v=>stripNear A W z v
  let d:=U.card
  let t:=weight
  have hqw := (mem_erase.mp (mem_filter.mp hq).1).2
  have hC : C⊆W := subset_trans (inducedComp_subset hqw) (erase_subset _ _)
  have hN : N⊆W := filter_subset _ _
  have hY : W\X⊆W := sdiff_subset
  have hZ : z∈W\X := mem_sdiff.mpr ⟨hz,hzX⟩
  have hδa : p-a≤δ := le_max_left _ _
  have hδc : p-c≤δ := le_max_right _ _
  obtain ⟨hCR,hCX⟩:=centre_comp_target_card (X:=X) (N:=N) hC
  change ((W\X)∩C).card=α+r at hCR
  change (X∩C).card=κ+x at hCX
  obtain ⟨hFR,hFX⟩:=centre_comp_far_card (X:=X) (N:=N) hC
  change ((W\X)∩F).card=α at hFR
  change (X∩F).card=κ at hFX
  have hNR : ((W\X)∩N).card=a := by
    congr 1
    ext v
    simp only [mem_sdiff,mem_inter]
    constructor
    · tauto
    · intro hv; exact ⟨⟨hN hv.1,hv.2⟩,hv.1⟩
  have hNX : (X∩N).card=c := by rw [inter_comm]
  have hfarR : ∀ v∈F\X,t v≤((κ+x:ℕ):ℤ) := by
    intro v hv
    have hvF := (mem_sdiff.mp hv).1
    have hvC := (mem_sdiff.mp hvF).1
    have hvN := (mem_sdiff.mp hvF).2
    have h := centre_far_target_count hs hX hqw hvC hvN
    rw [hCX,ite_eq_right (by simp [hzX])] at h
    simp at h
    have hw := hNear v (hC hvC)
    rw [ite_eq_right (mem_sdiff.mp hv).2] at hw
    exact hw.trans (by exact_mod_cast h)
  have hfarX : ∀ v∈F∩X,t v≤((α+r+(if stripNear A W z v then 1 else 0):ℕ):ℤ) := by
    intro v hv
    have hvF := (mem_inter.mp hv).1
    have hvC := (mem_sdiff.mp hvF).1
    have hvN := (mem_sdiff.mp hvF).2
    have h := centre_far_target_count hs hY hqw hvC hvN
    rw [hCR] at h
    simp only [hZ,true_and] at h
    have hw := hNear v (hC hvC)
    rw [ite_eq_left (mem_inter.mp hv).2] at hw
    exact hw.trans (by exact_mod_cast h)
  have hnearR : ∀ v∈K\X,t v≤((min p c+min δ κ:ℕ):ℤ) := by
    intro v hv
    have hvC:=(mem_inter.mp (mem_sdiff.mp hv).1).1
    have h:=centre_neighbour_target_count hs hX hqw hvC
    rw [hNX,hFX] at h
    have hw := hNear v (hC hvC)
    rw [ite_eq_right (mem_sdiff.mp hv).2] at hw
    have h1 : t v≤((c+κ:ℕ):ℤ) := hw.trans (by exact_mod_cast h)
    have h2:=hcap v (hC hvC)
    have hm : t v≤((min p (c+κ):ℕ):ℤ) := by
      push_cast
      exact le_min h2 h1
    exact hm.trans (by exact_mod_cast min_credit p c κ δ hδc)
  have hnearX : ∀ v∈K∩X,t v≤((min p a+min δ α:ℕ):ℤ) := by
    intro v hv
    have hvC:=(mem_inter.mp (mem_inter.mp hv).1).1
    have h:=centre_neighbour_target_count hs hY hqw hvC
    rw [hNR,hFR] at h
    have hw := hNear v (hC hvC)
    rw [ite_eq_left (mem_inter.mp hv).2] at hw
    have h1 : t v≤((a+α:ℕ):ℤ) := hw.trans (by exact_mod_cast h)
    have h2:=hcap v (hC hvC)
    have hm : t v≤((min p (a+α):ℕ):ℤ) := by
      push_cast
      exact le_min h2 h1
    exact hm.trans (by exact_mod_cast min_credit p a α δ hδa)
  have hsumR := sum_le_sum hfarR
  have hsumX := sum_le_sum hfarX
  have hsumNR := sum_le_sum hnearR
  have hsumNX := sum_le_sum hnearX
  simp only [sum_const,nsmul_eq_mul] at hsumR hsumNR hsumNX
  change (∑ v∈F\X,t v)≤(α:ℤ)*((κ+x:ℕ):ℤ) at hsumR
  change (∑ v∈K\X,t v)≤(r:ℤ)*((min p c+min δ κ:ℕ):ℤ) at hsumNR
  change (∑ v∈K∩X,t v)≤(x:ℤ)*((min p a+min δ α:ℕ):ℤ) at hsumNX
  have hsumX' : (∑ v∈F∩X,t v)≤(κ:ℤ)*(α+r)+(d:ℤ) := by
    push_cast at hsumX
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hsumX
    have hD : ∑ v∈F∩X,(if stripNear A W z v then (1:ℤ) else 0)=(d:ℤ) := by
      dsimp [d,U]
      rw [card_filter]
      push_cast
      apply sum_congr rfl
      intro v hv
      split <;> simp_all
    rw [hD] at hsumX
    exact hsumX
  have hS : α+κ+r+x=C.card := by
    have h1:=splitFinset_card F X
    have h2:=splitFinset_card K X
    have h3:=splitFinset_card C N
    change α+κ=F.card at h1
    change r+x=K.card at h2
    change F.card+K.card=C.card at h3
    omega
  have hE:=centre_component_size hs hl hq
  change C.card≤e+1 at hE
  have hdκ : d≤κ := card_le_card (filter_subset _ _)
  have hde : d≤e := centre_far_two_count (X:=X) hs hl hz hqw
  have hd0 : r+x=0 → d=0 := by
    intro h
    have h2:=splitFinset_card K X
    change r+x=K.card at h2
    have hK : K.card=0 := by omega
    exact centre_far_two_zero (X:=X) hs hl hz hqw hK
  have hNum:=stripG_component_bound α κ r x d e δ (by omega) hdκ hde hd0
  have hsum : (∑ v∈C,t v)=(∑ v∈F\X,t v)+(∑ v∈F∩X,t v)+(∑ v∈K\X,t v)+(∑ v∈K∩X,t v) := by
    rw [splitFinset_sum C N t]
    change (∑ v∈F,t v)+(∑ v∈K,t v)=_
    rw [splitFinset_sum F X t,splitFinset_sum K X t]
    ring
  change (∑ v∈C,t v)≤((r*min p c+x*min p a+stripG e+min δ e:ℕ):ℤ)
  rw [hsum]
  push_cast at hsumR hsumNR hsumNX ⊢
  zify at hNum
  nlinarith only [hsumR,hsumX',hsumNR,hsumNX,hNum]
#print axioms centre_local_weight


theorem centre_root_card_sum {A : Fin n→Fin n→Bool} {W T : Finset (Fin n)} {z : Fin n}
    (hs : ∀ x y,A x y=A y x) (hT : T⊆W) (hz : z∉T) :
    ∑ q∈roots (inducedAdj A W) z W,(T∩comp (inducedAdj A W) z q).card=T.card := by
  classical
  have h:=root_partition (A:=inducedAdj A W) (b:=z) (S:=W) (T:=T) (inducedAdj_symm hs) hT hz
  dsimp only at h
  rw [←card_biUnion h.2,←h.1]

theorem centre_weight_global {A : Fin n→Fin n→Bool} {W X : Finset (Fin n)} {z : Fin n}
    {p : ℕ} (weight : Fin n→ℤ)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hX : X⊆W) (hz : z∈W) (hzX : z∉X)
    (hcap : ∀ v∈W,weight v≤p)
    (hNear : ∀ v∈W,weight v≤((nearOpposite A W (if v∈X then W\X else X) v).card:ℤ)) :
    let N:=closedNbrW A W z
    let a:=(N\X).card
    let c:=(N∩X).card
    let δ:=max (p-a) (p-c)
    let e:=(insideEdges A (W.erase z)).card
    ∑ v∈W,weight v≤((a*min p c+c*min p a+(p-c)+δ+1+stripG e:ℕ):ℤ) := by
  classical
  dsimp only
  let J:=inducedAdj A W
  let Q:=roots J z W
  let C:=comp J z
  let N:=closedNbrW A W z
  let a:=(N\X).card
  let c:=(N∩X).card
  let δ:=max (p-a) (p-c)
  let e:=(insideEdges A (W.erase z)).card
  let es:=fun q=>(insideEdges A (C q)).card
  let r:=fun q=>((C q∩N)\X).card
  let x:=fun q=>((C q∩N)∩X).card
  have hN : N⊆W := filter_subset _ _
  have hzN : z∈N := mem_filter.mpr ⟨hz,Or.inl rfl⟩
  have hzR : z∈N\X := mem_sdiff.mpr ⟨hzN,hzX⟩
  have hpart:=centre_component_partition (W:=W) (z:=z) hs
  change Q.biUnion C=W.erase z ∧ (↑Q:Set (Fin n)).PairwiseDisjoint C at hpart
  have hE:=centre_component_edges (W:=W) (z:=z) hs
  change ∑ q∈Q,es q=e at hE
  have hR0 := centre_root_card_sum (A:=A) (W:=W) (T:=(N\X).erase z) (z:=z) hs (subset_trans (erase_subset _ _) (subset_trans sdiff_subset hN)) (by simp)
  have hR1 : ∑ q∈Q,r q=∑ q∈Q,(((N\X).erase z)∩C q).card := by
    apply sum_congr rfl
    intro q hq
    change ((C q∩N)\X).card=(((N\X).erase z)∩C q).card
    congr 1
    ext v
    simp only [mem_inter,mem_sdiff,mem_erase]
    constructor
    · intro hv
      have hvz:=(comp_mem.mp hv.1.1).1
      exact ⟨⟨hvz,hv.1.2,hv.2⟩,hv.1.1⟩
    · tauto
  have hR : (∑ q∈Q,r q)+1=a := by
    rw [hR1]
    change (∑ q∈Q,(((N\X).erase z)∩C q).card)=((N\X).erase z).card at hR0
    rw [hR0,card_erase_of_mem hzR]
    have hapos : 0<a := card_pos.mpr ⟨z,hzR⟩
    change a-1+1=a
    omega
  have hX0 := centre_root_card_sum (A:=A) (W:=W) (T:=N∩X) (z:=z) hs (subset_trans inter_subset_left hN) (by simp [hzX])
  have hX1 : ∑ q∈Q,x q=∑ q∈Q,((N∩X)∩C q).card := by
    apply sum_congr rfl
    intro q hq
    change ((C q∩N)∩X).card=((N∩X)∩C q).card
    congr 1
    ext v
    simp only [mem_inter]
    tauto
  have hXs : ∑ q∈Q,x q=c := by rw [hX1]; exact hX0
  have hlocal : ∀ q∈Q,(∑ v∈C q,weight v)≤
      ((r q*min p c+x q*min p a+stripG (es q)+min δ (es q):ℕ):ℤ) := by
    intro q hq
    exact centre_local_weight weight hs hl hX hz hzX hq hcap hNear
  have hh := sum_le_sum hlocal
  push_cast at hh
  simp only [sum_add_distrib] at hh
  rw [←sum_mul,←sum_mul] at hh
  have hR' : (∑ q∈Q,(r q:ℤ))+1=a := by exact_mod_cast hR
  have hX' : ∑ q∈Q,(x q:ℤ)=c := by exact_mod_cast hXs
  rw [hX'] at hh
  have hG := stripG_sum_credit Q es δ
  rw [hE] at hG
  have hG' : ∑ q∈Q,((stripG (es q)+min δ (es q)):ℤ)≤((stripG e+δ+1:ℕ):ℤ) := by
    have hd:=min_le_left δ e
    have hB : (if 2≤e then 1 else 0)≤1 := by split <;> omega
    exact_mod_cast (show ∑ q∈Q,(stripG (es q)+min δ (es q))≤stripG e+δ+1 by omega)
  push_cast at hG'
  rw [sum_add_distrib] at hG'
  rw [←sum_biUnion hpart.2,hpart.1] at hh
  have hzcap := hcap z hz
  have hzsum : (p:ℤ)=((min p c:ℕ):ℤ)+(p-c:ℕ) := by
    exact_mod_cast (show p=min p c+(p-c) by omega)
  have hzsplit := sum_erase_add W weight hz
  change ∑ v∈W,weight v≤((a*min p c+c*min p a+(p-c)+δ+1+stripG e:ℕ):ℤ)
  push_cast
  push_cast at hzsum
  have hM:=congrArg (fun v:ℤ=>v*min (p:ℤ) (c:ℤ)) hR'
  nlinarith only [hh,hM,hG',hzcap,hzsum,hzsplit]
#print axioms centre_weight_global


theorem centre_flip_opposite {W X : Finset (Fin n)} {v : Fin n} (hX : X⊆W) (hv : v∈W) :
    (if v∈W\X then W\(W\X) else W\X)=(if v∈X then W\X else X) := by
  classical
  by_cases hx : v∈X
  · have hn : v∉W\X := by simp [hx]
    rw [ite_eq_right hn,ite_eq_left hx]
  · have hy : v∈W\X := mem_sdiff.mpr ⟨hv,hx⟩
    rw [ite_eq_left hy,ite_eq_right hx]
    ext y
    simp only [mem_sdiff]
    constructor
    · tauto
    · intro hy; exact ⟨hX hy,by tauto⟩

theorem actual_centre_lemma3 {A B : Fin n→Fin n→Bool} {W X R : Finset (Fin n)} {z : Fin n}
    {p : ℕ}
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hX : X⊆W) (hz : z∈W)
    (hcap : ∀ v∈W,stripVertexWeight A B W X R v≤p) :
    let Y:=if z∈X then W\X else X
    let N:=closedNbrW A W z
    let a:=(N\Y).card
    let c:=(N∩Y).card
    let e:=(insideEdges A (W.erase z)).card
    ∑ v∈W,stripVertexWeight A B W X R v≤
      ((a*min p c+c*min p a+(p-c)+max (p-a) (p-c)+1+stripG e:ℕ):ℤ) := by
  classical
  dsimp only
  by_cases hzX : z∈X
  · rw [ite_eq_left hzX]
    have hzY : z∉W\X := by simp [hzX]
    exact centre_weight_global (stripVertexWeight A B W X R) hs hl sdiff_subset hz hzY hcap (by
      intro v hv
      rw [centre_flip_opposite hX hv]
      exact weight_le_near)
  · rw [ite_eq_right hzX]
    exact centre_weight_global (stripVertexWeight A B W X R) hs hl hX hz hzX hcap (fun v hv=>weight_le_near)
#print axioms actual_centre_lemma3

def stripCentreL (p a c : ℕ) := a*min c p+c*min a p+(p-c)+max (p-a) (p-c)

theorem stripCentreL_bound (p a c q : ℕ) (hp : 1≤p) (hs : a+c+q=2*p) :
    2*stripCentreL p a c+4*p*q≤4*p^2+(q+1)^2 := by
  unfold stripCentreL
  by_cases ha : a≤p
  · by_cases hc : c≤p
    · let x:=p-a
      let y:=p-c
      have hax : a+x=p := by dsimp [x]; omega
      have hcy : c+y=p := by dsimp [y]; omega
      have hxy : x+y=q := by omega
      rw [min_eq_left hc,min_eq_left ha]
      change 2*(a*c+c*a+y+max x y)+4*p*q≤_
      have heq : a*c+x*p+y*p=p*p+x*y := by nlinarith
      rcases le_total x y with h|h
      · rw [max_eq_right h]
        have hh := sq_nonneg ((y:ℤ)-(x:ℤ)-1)
        zify at *
        nlinarith
      · rw [max_eq_left h]
        have hh := sq_nonneg ((x:ℤ)-(y:ℤ))
        zify at *
        nlinarith
    · let d:=c-p
      let x:=p-a
      have hcp : c=p+d := by dsimp [d]; omega
      have hax : a+x=p := by dsimp [x]; omega
      have hxd : x=q+d := by omega
      have hd : 1≤d := by dsimp [d]; omega
      have hx : 1≤x := by omega
      have hz : p-c=0 := by omega
      rw [min_eq_right (by omega : p≤c),min_eq_left ha,hz]
      rw [Nat.add_zero,max_eq_left (Nat.zero_le _)]
      change 2*(a*p+c*a+x)+4*p*q≤_
      have h1:=Nat.mul_le_mul_left d (show 2≤p+x by omega)
      have h2:=sq_nonneg ((q:ℤ)-1)
      zify at *
      nlinarith
  · have hc : c≤p := by omega
    let d:=a-p
    let y:=p-c
    have hap : a=p+d := by dsimp [d]; omega
    have hcy : c+y=p := by dsimp [y]; omega
    have hyd : y=q+d := by omega
    have hd : 1≤d := by dsimp [d]; omega
    have hy : 1≤y := by omega
    have hz : p-a=0 := by omega
    rw [min_eq_left hc,min_eq_right (by omega : p≤a),hz,zero_max]
    change 2*(a*c+c*p+y+y)+4*p*q≤_
    have h1:=Nat.mul_le_mul_left d (show 2≤p+y by omega)
    have h2:=sq_nonneg ((q:ℤ)-1)
    zify at *
    nlinarith

#print axioms stripCentreL_bound

theorem stripG_upper (e : ℕ) : 2*stripG e≤(e+1)^2 := by
  unfold stripG
  have hd:=Nat.div_mul_le_self ((e+1)^2) 4
  omega

theorem stripCentreA2 (p a c q s r e : ℕ) (hp : 1≤p)
    (hs : a+c+q=2*p) (hq : 1≤q) (hbig : s+2≤a+c)
    (he : e+1=s+q) (hpr : s^2+1≤2*p*r)
    (hL : p*(2*p+r)≤stripCentreL p a c+1+stripG e) :
    q=1 ∧ s+3=2*p := by
  have hA:=stripCentreL_bound p a c q hp hs
  have hg:=stripG_upper e
  rw [he] at hg
  have h1 : 2*p*q≤q*(s+q+1)+1 := by nlinarith
  have h2:=Nat.mul_le_mul_left q (show s+q+2≤2*p by omega)
  have hq1 : q=1 := by nlinarith
  subst q
  constructor
  · rfl
  · nlinarith
#print axioms stripG_upper
#print axioms stripCentreA2


theorem stripCentreA_exclusion (p a c q s r e t : ℕ) (hp : 3≤p)
    (hs : a+c+q=2*p) (hq : 1≤q) (hbig : s+2≤a+c)
    (he : e+1=s+q) (hpr : s^2+1≤2*p*r)
    (hsr : s=r+t+1) (ht : t≤1) (ht9 : t=1 → 9≤p)
    (hL : p*(2*p+r)≤stripCentreL p a c+1+stripG e) : False := by
  obtain ⟨hq1,hs3⟩:=stripCentreA2 p a c q s r e (by omega) hs hq hbig he hpr hL
  subst q
  have hA:=stripCentreL_bound p a c 1 (by omega) hs
  have hg:=stripG_upper e
  rw [he] at hg
  rcases (show t=0 ∨ t=1 by omega) with ht0|ht1
  · subst t
    nlinarith
  · have hp9:=ht9 ht1
    subst t
    nlinarith
#print axioms stripCentreA_exclusion


theorem centre_delete_edges {A : Fin n→Fin n→Bool} {W : Finset (Fin n)} {z : Fin n}
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) (hz : z∈W) :
    (insideEdges A (W.erase z)).card+(closedNbrW A W z).card=(insideEdges A W).card+1 := by
  classical
  let E:=insideEdges A W
  let F:=insideEdges A (W.erase z)
  let I:=insideIncident A W z
  have hd : Disjoint F I := by
    rw [Finset.disjoint_left]
    intro e he hi
    have h1:=(mem_erase.mp (mem_filter.mp he).2.1).1
    have h2:=(mem_erase.mp (mem_filter.mp he).2.2).1
    exact (mem_filter.mp hi).2.elim h1 h2
  have hU : F∪I=E := by
    ext e
    simp only [F,I,E,insideIncident,insideEdges,mem_union,mem_filter,mem_erase]
    tauto
  have hC : F.card+I.card=E.card := by rw [←card_union_of_disjoint hd,hU]
  rw [closedNbrW_card hz hl]
  have hi:=insideIncident_card hs hl hz
  change I.card=degreeW A W z at hi
  change F.card+_ =E.card+1
  omega
#print axioms centre_delete_edges



theorem strip_caseA_graph {A B : Fin n→Fin n→Bool} {W X R : Finset (Fin n)} {p r t : ℕ} {z : Fin n}
    (hp : 3≤p) (hr : p≤r) (hr' : r≤2*p-3)
    (ht : t<HubEndpointCheck.strip p (2*p+r))
    (hX : X⊆W) (hsA : ∀ x y,A x y=A y x) (hlA : ∀ x,A x x=false)
    (hc : ∀ v∈W,stripVertexWeight A B W X R v≤p)
    (hdemand : ((p*(2*p+r):ℕ):ℤ)≤∑ v∈W,stripVertexWeight A B W X R v)
    (he : (insideEdges A W).card=2*p+r-1+t)
    (hz : z∈W)
    (hmed : r+t+3≤(closedNbrW A W z).card)
    (hsmall : (closedNbrW A W z).card≤2*p-1) : False := by
  classical
  let N:=closedNbrW A W z
  let Y:=if z∈X then W\X else X
  let a:=(N\Y).card
  let c:=(N∩Y).card
  let e:=(insideEdges A (W.erase z)).card
  let q:=2*p-N.card
  let s:=r+t+1
  have hsize := splitFinset_card N Y
  change a+c=N.card at hsize
  have hq : 1≤q := by dsimp [q,N]; omega
  have hs : a+c+q=2*p := by dsimp [q]; change N.card≤2*p-1 at hsmall; omega
  have hbig : s+2≤a+c := by dsimp [s]; change r+t+3≤N.card at hmed; omega
  have hd := centre_delete_edges hsA hlA hz
  change e+N.card=(insideEdges A W).card+1 at hd
  rw [he] at hd
  have heq : e+1=s+q := by dsimp [s,q]; omega
  have ⟨hpr,htbeta⟩:=strip_params hp hr hr' ht
  change s^2<2*p*r at hpr
  have hpr' : s^2+1≤2*p*r := by omega
  have hL := actual_centre_lemma3 hsA hlA hX hz hc
  change (∑ v∈W,stripVertexWeight A B W X R v)≤
    ((a*min p c+c*min p a+(p-c)+max (p-a) (p-c)+1+stripG e:ℕ):ℤ) at hL
  have hL' : p*(2*p+r)≤stripCentreL p a c+1+stripG e := by
    unfold stripCentreL
    rw [min_comm c p,min_comm a p]
    exact_mod_cast hdemand.trans hL
  obtain ⟨hq1,hs3⟩:=stripCentreA2 p a c q s r e (by omega) hs hq hbig heq hpr' hL'
  have hsr : s=r+t+1 := rfl
  have ht1 : t≤1 := by
    by_contra! h
    have hEq : 2*p*r=(s+3)*r := by rw [hs3]
    have hR : r+3≤s := by omega
    have hm:=Nat.mul_le_mul_left (s+3) hR
    nlinarith only [hpr',hEq,hm]
  have ht9 : t=1 → 9≤p := by
    intro h
    have hb:=htbeta (by omega)
    omega
  exact stripCentreA_exclusion p a c q s r e t hp hs hq hbig heq hpr' hsr ht1 ht9 hL'
#print axioms strip_caseA_graph

end WindowStructure
