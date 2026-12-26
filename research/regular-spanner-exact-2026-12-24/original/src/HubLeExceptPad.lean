import AllHubNo
open GraphClassRows HubEndpointCheck
namespace HubIntegrated
theorem good_le_no {n d p m ρ s L : ℕ}
    (hg : HubEndpointCheck.good d p s ρ=true)
    (hm : m+ρ≤s) (hLL : L≤p+ρ)
    (A : Fin n→Fin n→Bool) (isD : Fin n→Bool)
    (hl : ∀ x,A x x=false) (hs : ∀ x y,A x y=A y x)
    (he : (edgeSet A).card+2=d+L+m)
    (hD : ∑ x,indicator (isD x=true)=d)
    (hL : ∑ x,indicator (isD x=false)=L)
    (hDeg : ∀ x, if isD x then 2≤GraphClassRows.d A x ∧ GraphClassRows.d A x≤m+ρ else
      1≤GraphClassRows.d A x ∧ GraphClassRows.d A x≤p+ρ-1)
    (hNeed : ∀ x,isD x=true → d+p-1≤∑ v,indicator (A x v=true)*GraphClassRows.d A v) : False := by
  let Δ := max s (p+ρ-1)
  let T := d+p-1-Δ
  have h := HubEndpointCheck.good_spec hg
  change 4≤T ∧ 8≤Δ ∧
    4*((d+p-1:ℕ):ℝ)*d <
      (2*(d:ℝ)-2*s-p+ρ+4)*((((d+p-1:ℕ):ℝ)-Δ)*Δ+(d+p-1:ℕ)) at h
  have ht : T+Δ=d+p-1 := by dsimp [T]; omega
  have hT : ((T:ℕ):ℝ)=((d+p-1:ℕ):ℝ)-Δ := by
    dsimp [T]
    rw [Nat.cast_sub (by dsimp [T] at h; omega : Δ≤d+p-1)]
  have hpos : ∀ x,1≤GraphClassRows.d A x := by
    intro x
    have hh := hDeg x
    cases hx : isD x <;> simp [hx] at hh <;> omega
  have hmax : ∀ x,GraphClassRows.d A x≤Δ := by
    intro x
    have hh := hDeg x
    cases hx : isD x <;> simp [hx] at hh
    · exact le_trans hh.2 (le_max_right _ _)
    · exact le_trans (le_trans hh.2 hm) (le_max_left _ _)
  have hmin : ∀ x,isD x=true → 2≤GraphClassRows.d A x := by
    intro x hx
    have hh := hDeg x
    simp [hx] at hh
    exact hh.1
  have hn : ∀ x,isD x=true → T+Δ≤∑ v,indicator (A x v=true)*GraphClassRows.d A v := by
    rw [ht]
    exact hNeed
  have hstrict : 4*((T:ℝ)+Δ)*d <
      (2*(d:ℝ)-2*s-p+ρ+4)*((T:ℝ)*Δ+T+Δ) := by
    rw [hT]
    have hh : ((d+p-1:ℕ):ℝ)-Δ+Δ=((d+p-1:ℕ):ℝ) := by ring
    rw [hh]
    convert h.2.2 using 1; ring
  exact HubDischarge.hub_no_graph A isD h.1 h.2.1 hs hl hpos hmax hmin hn hD hL he hLL hm hstrict
#print axioms good_le_no

theorem hub_le_no_high {n d p m ρ L : ℕ}
    (hd : 39≤d) (hp : 2≤p) (hp' : p≤d)
    (hpar : (d*p)%2=0) (hρ : 1≤ρ) (hmpos : 1≤m)
    (hS : m+ρ≤sFor d p) (hcond : p*(d+1-p)≤ρ*(2*p+ρ-1))
    (hLL : L≤p+ρ)
    (A : Fin n→Fin n→Bool) (isD : Fin n→Bool)
    (hl : ∀ x,A x x=false) (hs : ∀ x y,A x y=A y x)
    (he : (edgeSet A).card+2=d+L+m)
    (hD : ∑ x,indicator (isD x=true)=d)
    (hL : ∑ x,indicator (isD x=false)=L)
    (hDeg : ∀ x, if isD x then 2≤GraphClassRows.d A x ∧ GraphClassRows.d A x≤m+ρ else
      1≤GraphClassRows.d A x ∧ GraphClassRows.d A x≤p+ρ-1)
    (hNeed : ∀ x,isD x=true → d+p-1≤∑ v,indicator (A x v=true)*GraphClassRows.d A v) : False := by
  have hr : ρ<sFor d p := by omega
  have hg : good d p (sFor d p) ρ=true := by
    by_cases H : d≤999
    · exact pair_sound (show 1≤d by omega) hp hp' hpar hρ hr hcond (row_sound hp hp' (rows_sound hd H allRows))
    · exact large_good (show 1000≤d+1 by omega) hp hp' hρ hr hcond
  exact good_le_no hg hS hLL A isD hl hs he hD hL hDeg hNeed
#print axioms hub_le_no_high
end HubIntegrated

open GraphClassRows HubDischarge RefinedHub
namespace RefinedCheck
noncomputable section
theorem refined_le_no {n d p m ρ L : ℕ} {A C den : ℤ} {ks : List ℕ}
    (hv : valid d p m ρ A C den ks=true)
    (G : Fin n→Fin n→Bool) (isD : Fin n→Bool)
    (hl : ∀ x,G x x=false) (hs : ∀ x y,G x y=G y x)
    (he : (edgeSet G).card+2=d+L+m) (hLL : L≤p+ρ)
    (hD : ∑ x,indicator (isD x=true)=d)
    (hL : ∑ x,indicator (isD x=false)=L)
    (hDeg : ∀ x, if isD x then 2≤GraphClassRows.d G x ∧ GraphClassRows.d G x≤m+ρ else
      1≤GraphClassRows.d G x ∧ GraphClassRows.d G x≤p+ρ-1)
    (hNeed : ∀ x,isD x=true → d+p-1≤∑ v,indicator (G x v=true)*GraphClassRows.d G v) : False := by
  unfold valid at hv
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hden,hA,hAlam,hC,hstrict⟩,hminOK⟩,hpair⟩ := hv
  let c : ℝ := (C:ℝ)/den
  let lam : ℝ := (A:ℝ)/den
  let F := floorR (m+ρ) (p+ρ-1) A C den
  let M := max (m+ρ) (p+ρ-1)
  have hp : 0<(den:ℝ) := by exact_mod_cast hden
  have hc : c≤4 := by
    apply (div_le_iff₀ hp).2
    exact_mod_cast hC.le
  have hlam : lam≤1 := by
    apply (div_le_iff₀ hp).2
    simpa using (show (A:ℝ)≤den by exact_mod_cast hAlam)
  have hpos : ∀ x,1≤degree G x := by
    intro x
    rw [degree_eq]
    have hh := hDeg x
    cases hx : isD x <;> simp [hx] at hh <;> omega
  have hmax : ∀ x,degree G x≤M := by
    intro x
    rw [degree_eq]
    have hh := hDeg x
    cases hx : isD x <;> simp [hx] at hh
    · exact le_trans hh.2 (le_max_right _ _)
    · exact le_trans hh.2 (le_max_left _ _)
  have hmin : ∀ x,isD x=true→2≤degree G x := by
    intro x hx
    rw [degree_eq]
    have hh := hDeg x
    simp [hx] at hh
    exact hh.1
  have hn : ∀ x,isD x=true→d+p-1≤∑ y∈neighbours G x,degree G y := by
    intro x hx
    have h : (∑ y∈neighbours G x,degree G y) =
        ∑ y,indicator (G x y=true)*GraphClassRows.d G y := by
      simp only [neighbours,Finset.sum_filter,degree_eq]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : G x y=true <;> simp [hy,indicator]
    rw [h]
    exact hNeed x hx
  have hf : ∀ x,F (degree G x)≤send2 c lam (isD x) (degree G x) := by
    intro x
    have hh := hDeg x
    have h1 := hpos x
    cases hx : isD x
    · simp [hx] at hh
      have hk : degree G x≤p+ρ-1 := by rw [degree_eq]; exact hh.2
      simpa only [hx,send2,Bool.false_eq_true,ite_false,F,lam] using
        (floor_left (D := m+ρ) (C := C) hden h1 hk)
    · simp [hx] at hh
      have hk : degree G x≤m+ρ := by rw [degree_eq]; exact hh.2
      have h2 := hmin x hx
      by_cases h4 : 4≤degree G x
      · have h4R : (4:ℝ)≤degree G x := by exact_mod_cast h4
        simpa only [hx,send2,ite_true,g,h4R,F,c] using
          (floor_rightHigh (L := p+ρ-1) (A := A) hden h4 hk)
      · have h4R : ¬(4:ℝ)≤degree G x := by exact_mod_cast h4
        simpa only [hx,send2,ite_true,g,h4R,ite_false,F] using
          (floor_rightLow (L := p+ρ-1) (A := A) (C := C) hden h2 (by omega) hk)
  have h2 : ∀ a b,1≤a → a≤M → 1≤b → b≤M → d+p-1≤a+b → c-2≤F a+F b := by
    intro a b ha ha' hb hb' hab
    exact pair_real hden hpair ha ha' hb hb' hab
  have h3 : ∀ a b e,1≤a → a≤M → 1≤b → b≤M → 1≤e → e≤M → d+p-1≤a+b+e → c-3≤F a+F b+F e := by
    intro a b e ha ha' hb hb' he0 he' hab
    exact triple_real hden hminOK hpair ha ha' hb hb' he0 he' hab
  have H := discharge2 G isD c lam (d+p-1) M F hc hlam hs hpos hmax hmin hn hf h2 h3
  have hleft : (∑ x,if isD x then c else lam)=
      c*(∑ x,(indicator (isD x=true):ℝ))+lam*(∑ x,(indicator (isD x=false):ℝ)) := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    cases isD x <;> simp [indicator]
  have hDR : (∑ x,(indicator (isD x=true):ℝ))=(d:ℝ) := by exact_mod_cast hD
  have hLR : (∑ x,(indicator (isD x=false):ℝ))=(L:ℝ) := by exact_mod_cast hL
  have hr : (∑ x,(degree G x:ℝ))=2*((edgeSet G).card:ℝ) := by
    simp_rw [degree_eq]
    exact_mod_cast degreeSumEdges G hs hl
  rw [hleft,hDR,hLR,hr] at H
  have heR : ((edgeSet G).card:ℝ)+2=(d:ℝ)+L+m := by exact_mod_cast he
  have hLLR : (L:ℝ)≤(p:ℝ)+ρ := by exact_mod_cast hLL
  have hmon := mul_nonneg (show 0≤2-lam by linarith) (show 0≤(p:ℝ)+ρ-L by linarith)
  have H' : c*d+lam*(p+ρ)≤2*((d:ℝ)+p+ρ+m-2) := by nlinarith only [H,heR,hmon]
  have hm := mul_le_mul_of_nonneg_right H' hp.le
  have hcD : c*d*(den:ℝ)=(C:ℝ)*d := by
    calc
      _=c*den*d := by ring
      _=_ := by rw [show c*(den:ℝ)=C from div_mul_cancel₀ _ hp.ne']
  have hlamL : lam*(p+ρ)*(den:ℝ)=(A:ℝ)*((p:ℝ)+ρ) := by
    calc
      _=lam*den*(p+ρ) := by ring
      _=_ := by rw [show lam*(den:ℝ)=A from div_mul_cancel₀ _ hp.ne']
  have hstrictR : 2*(den:ℝ)*d+(2*den-A)*((p:ℝ)+ρ)+2*den*m-4*den<(C:ℝ)*d := by exact_mod_cast hstrict
  nlinarith only [hm,hcD,hlamL,hstrictR]
#print axioms refined_le_no

end
end RefinedCheck

namespace RefinedCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
def smw0 : List Witness := [⟨4,3,1,1,84000000,476000160,160000000,[1,2,2,3]⟩,⟨5,4,1,1,0,720000200,200000000,[1,2,2,3,4]⟩,⟨6,2,1,2,6000000,716000240,240000000,[1,2,2,3]⟩,⟨6,3,1,2,102000000,715000240,240000000,[1,2,2,3,4]⟩,⟨6,4,1,2,162000000,718000240,240000000,[1,2,2,3,4,5]⟩,⟨6,5,1,1,0,880000240,240000000,[1,2,2,3,4,5]⟩,⟨6,5,2,1,6000000,954000240,240000000,[1,2,2,3,4,5]⟩,⟨6,5,1,2,6000000,953000240,240000000,[1,2,2,3,4,5,6]⟩,⟨7,2,1,3,189000000,745000280,280000000,[1,2,2,3,4]⟩,⟨7,4,1,2,0,960000280,280000000,[1,2,2,3,4,5]⟩,⟨7,4,2,2,175000000,890000280,280000000,[1,2,2,3,4,5]⟩,⟨7,4,1,3,168000000,872000280,280000000,[1,2,2,3,4,5,6]⟩,⟨8,2,1,3,8000000,955000320,320000000,[1,2,2,3,4]⟩,⟨8,2,2,3,256000000,880000320,320000000,[1,2,2,3,4,5]⟩,⟨8,2,1,4,216000000,878000320,320000000,[1,2,2,3,4,5]⟩]
theorem smw0Pass : smw0.all checkW=true := by decide +kernel
#print axioms smw0Pass
def smw1 : List Witness := [⟨8,4,1,3,64000000,1064000320,320000000,[1,2,2,3,4,5,6]⟩,⟨8,4,2,3,184000000,1039000320,320000000,[1,2,2,3,4,5,6]⟩,⟨8,4,1,4,200000000,1000000320,320000000,[1,2,2,3,4,5,6,7]⟩,⟨8,5,1,2,0,1120000320,320000000,[1,2,2,3,4,5,6]⟩,⟨8,5,2,2,120000000,1095000320,320000000,[1,2,2,3,4,5,6]⟩,⟨8,5,3,2,216000000,1091000320,320000000,[1,2,2,3,4,5,6]⟩,⟨8,5,1,3,104000000,1096000320,320000000,[1,2,2,3,4,5,6,7]⟩,⟨8,5,2,3,248000000,1032000320,320000000,[1,2,2,3,4,5,6,7]⟩,⟨8,5,1,4,256000000,992000320,320000000,[1,2,2,3,4,5,6,7,8]⟩,⟨8,7,1,3,88000000,1250000320,320000000,[1,2,2,3,4,5,6,7,8,9]⟩,⟨9,4,1,3,0,1200000360,360000000,[1,2,2,3,4,5,6]⟩,⟨9,4,2,3,63000000,1231000360,360000000,[1,2,2,3,4,5,6]⟩,⟨10,2,1,3,0,1120000400,400000000,[1,2,2,3,4]⟩,⟨10,2,2,3,0,1200000400,400000000,[1,2,2,3,4,5]⟩,⟨10,2,3,3,220000000,1170000400,400000000,[1,2,2,3,4,5,6]⟩]
theorem smw1Pass : smw1.all checkW=true := by decide +kernel
#print axioms smw1Pass
def smw2 : List Witness := [⟨10,3,1,3,0,1200000400,400000000,[1,2,2,3,4,5]⟩,⟨10,3,2,3,0,1280000400,400000000,[1,2,2,3,4,5]⟩,⟨10,3,3,3,270000000,1198000400,400000000,[1,2,2,3,4,5,6]⟩,⟨10,4,1,3,0,1280000400,400000000,[1,2,2,3,4,5,6]⟩,⟨10,4,2,3,0,1360000400,400000000,[1,2,2,3,4,5,6]⟩,⟨10,4,3,3,50000000,1405000400,400000000,[1,2,2,3,4,5,6]⟩,⟨10,5,1,3,0,1360000400,400000000,[1,2,2,3,4,5,6,7]⟩,⟨10,5,2,3,0,1440000400,400000000,[1,2,2,3,4,5,6,7]⟩,⟨10,5,3,3,110000000,1432000400,400000000,[1,2,2,3,4,5,6,7]⟩,⟨11,2,1,4,0,1280000440,440000000,[1,2,2,3,4,5]⟩,⟨11,2,2,4,77000000,1318000440,440000000,[1,2,2,3,4,5,6]⟩,⟨11,2,3,4,242000000,1308000440,440000000,[1,2,2,3,4,5,6,7]⟩,⟨11,6,1,3,0,1520000440,440000000,[1,2,2,3,4,5,6,7,8]⟩,⟨11,6,2,3,0,1600000440,440000000,[1,2,2,3,4,5,6,7,8]⟩,⟨11,6,3,3,22000000,1662000440,440000000,[1,2,2,3,4,5,6,7,8]⟩]
theorem smw2Pass : smw2.all checkW=true := by decide +kernel
#print axioms smw2Pass
def smw3 : List Witness := [⟨11,6,4,3,132000000,1652000440,440000000,[1,2,2,3,4,5,6,7,8]⟩,⟨11,6,1,4,0,1600000440,440000000,[1,2,2,3,4,5,6,7,8,9]⟩,⟨11,6,2,4,22000000,1660000440,440000000,[1,2,2,3,4,5,6,7,8,9]⟩,⟨11,6,3,4,275000000,1510000440,440000000,[1,2,2,3,4,5,6,7,8,9]⟩,⟨12,2,1,4,0,1360000480,480000000,[1,2,2,3,4,5]⟩,⟨12,2,2,4,0,1440000480,480000000,[1,2,2,3,4,5,6]⟩,⟨12,2,3,4,108000000,1466000480,480000000,[1,2,2,3,4,5,6,7]⟩,⟨12,2,4,4,312000000,1444000480,480000000,[1,2,2,3,4,5,6,7,8]⟩,⟨12,3,1,4,0,1440000480,480000000,[1,2,2,3,4,5,6]⟩,⟨12,3,2,4,0,1520000480,480000000,[1,2,2,3,4,5,6]⟩,⟨12,3,3,4,192000000,1488000480,480000000,[1,2,2,3,4,5,6,7]⟩,⟨12,3,4,4,336000000,1484000480,480000000,[1,2,2,3,4,5,6,7,8]⟩,⟨12,6,1,3,0,1600000480,480000000,[1,2,2,3,4,5,6,7,8]⟩,⟨12,6,2,3,0,1680000480,480000000,[1,2,2,3,4,5,6,7,8]⟩,⟨12,6,3,3,0,1760000480,480000000,[1,2,2,3,4,5,6,7,8]⟩]
theorem smw3Pass : smw3.all checkW=true := by decide +kernel
#print axioms smw3Pass
def smw4 : List Witness := [⟨12,6,4,3,0,1840000480,480000000,[1,2,2,3,4,5,6,7,8]⟩,⟨12,6,5,3,132000000,1821000480,480000000,[1,2,2,3,4,5,6,7,8]⟩,⟨12,6,1,4,0,1680000480,480000000,[1,2,2,3,4,5,6,7,8,9]⟩,⟨12,6,2,4,0,1760000480,480000000,[1,2,2,3,4,5,6,7,8,9]⟩,⟨12,6,3,4,0,1840000480,480000000,[1,2,2,3,4,5,6,7,8,9]⟩,⟨12,6,4,4,300000000,1670000480,480000000,[1,2,2,3,4,5,6,7,8,9]⟩,⟨12,6,1,5,0,1760000480,480000000,[1,2,2,3,4,5,6,7,8,9,10]⟩,⟨12,6,2,5,204000000,1653000480,480000000,[1,2,2,3,4,5,6,7,8,9,10]⟩,⟨12,6,3,5,300000000,1645000480,480000000,[1,2,2,3,4,5,6,7,8,9,10]⟩,⟨12,7,1,3,0,1680000480,480000000,[1,2,2,3,4,5,6,7,8,9]⟩,⟨12,7,2,3,0,1760000480,480000000,[1,2,2,3,4,5,6,7,8,9]⟩,⟨12,7,3,3,0,1840000480,480000000,[1,2,2,3,4,5,6,7,8,9]⟩,⟨12,7,4,3,60000000,1870000480,480000000,[1,2,2,3,4,5,6,7,8,9]⟩,⟨12,7,5,3,168000000,1860000480,480000000,[1,2,2,3,4,5,6,7,8,9]⟩,⟨12,7,1,4,0,1760000480,480000000,[1,2,2,3,4,5,6,7,8,9,10]⟩]
theorem smw4Pass : smw4.all checkW=true := by decide +kernel
#print axioms smw4Pass
def smw5 : List Witness := [⟨12,7,2,4,0,1840000480,480000000,[1,2,2,3,4,5,6,7,8,9,10]⟩,⟨12,7,3,4,60000000,1865000480,480000000,[1,2,2,3,4,5,6,7,8,9,10]⟩,⟨12,7,4,4,360000000,1670000480,480000000,[1,2,2,3,4,5,6,7,8,9,10]⟩,⟨12,7,1,5,0,1840000480,480000000,[1,2,2,3,4,5,6,7,8,9,10,11]⟩,⟨12,7,2,5,264000000,1656000480,480000000,[1,2,2,3,4,5,6,7,8,9,10,11]⟩,⟨12,7,3,5,348000000,1652000480,480000000,[1,2,2,3,4,5,6,7,8,9,10,11]⟩,⟨14,7,1,4,0,1920000560,560000000,[1,2,2,3,4,5,6,7,8,9,10]⟩,⟨14,7,2,4,0,2000000560,560000000,[1,2,2,3,4,5,6,7,8,9,10]⟩,⟨14,7,3,4,0,2080000560,560000000,[1,2,2,3,4,5,6,7,8,9,10]⟩,⟨14,7,4,4,0,2160000560,560000000,[1,2,2,3,4,5,6,7,8,9,10]⟩,⟨14,7,5,4,14000000,2229000560,560000000,[1,2,2,3,4,5,6,7,8,9,10]⟩,⟨15,4,1,5,0,1840000600,600000000,[1,2,2,3,4,5,6,7,8]⟩,⟨15,4,2,5,0,1920000600,600000000,[1,2,2,3,4,5,6,7,8]⟩,⟨15,4,3,5,0,2000000600,600000000,[1,2,2,3,4,5,6,7,8]⟩,⟨15,4,4,5,195000000,1963000600,600000000,[1,2,2,3,4,5,6,7,8,9]⟩]
theorem smw5Pass : smw5.all checkW=true := by decide +kernel
#print axioms smw5Pass
def smw6 : List Witness := [⟨15,4,5,5,345000000,1953000600,600000000,[1,2,2,3,4,5,6,7,8,9,10]⟩,⟨15,4,6,5,495000000,1943000600,600000000,[1,2,2,3,4,5,6,7,8,9,10,11]⟩,⟨15,4,1,6,0,1920000600,600000000,[1,2,2,3,4,5,6,7,8,9]⟩,⟨15,4,2,6,0,2000000600,600000000,[1,2,2,3,4,5,6,7,8,9]⟩,⟨15,4,3,6,180000000,1960000600,600000000,[1,2,2,3,4,5,6,7,8,9]⟩,⟨15,4,4,6,315000000,1950000600,600000000,[1,2,2,3,4,5,6,7,8,9,10]⟩,⟨15,4,5,6,450000000,1940000600,600000000,[1,2,2,3,4,5,6,7,8,9,10,11]⟩,⟨15,8,1,4,0,2080000600,600000000,[1,2,2,3,4,5,6,7,8,9,10,11]⟩,⟨15,8,2,4,0,2160000600,600000000,[1,2,2,3,4,5,6,7,8,9,10,11]⟩,⟨15,8,3,4,0,2240000600,600000000,[1,2,2,3,4,5,6,7,8,9,10,11]⟩,⟨15,8,4,4,0,2320000600,600000000,[1,2,2,3,4,5,6,7,8,9,10,11]⟩,⟨15,8,5,4,15000000,2388000600,600000000,[1,2,2,3,4,5,6,7,8,9,10,11]⟩,⟨15,8,6,4,135000000,2372000600,600000000,[1,2,2,3,4,5,6,7,8,9,10,11]⟩,⟨15,8,1,5,0,2160000600,600000000,[1,2,2,3,4,5,6,7,8,9,10,11,12]⟩,⟨15,8,2,5,0,2240000600,600000000,[1,2,2,3,4,5,6,7,8,9,10,11,12]⟩]
theorem smw6Pass : smw6.all checkW=true := by decide +kernel
#print axioms smw6Pass
def smw7 : List Witness := [⟨15,8,3,5,0,2320000600,600000000,[1,2,2,3,4,5,6,7,8,9,10,11,12]⟩,⟨15,8,4,5,15000000,2387000600,600000000,[1,2,2,3,4,5,6,7,8,9,10,11,12]⟩,⟨15,8,5,5,390000000,2142000600,600000000,[1,2,2,3,4,5,6,7,8,9,10,11,12]⟩,⟨16,4,1,5,0,1920000640,640000000,[1,2,2,3,4,5,6,7,8]⟩,⟨16,4,2,5,0,2000000640,640000000,[1,2,2,3,4,5,6,7,8]⟩,⟨16,4,3,5,0,2080000640,640000000,[1,2,2,3,4,5,6,7,8]⟩,⟨16,4,4,5,0,2160000640,640000000,[1,2,2,3,4,5,6,7,8,9]⟩,⟨16,4,5,5,240000000,2105000640,640000000,[1,2,2,3,4,5,6,7,8,9,10]⟩,⟨16,4,6,5,384000000,2104000640,640000000,[1,2,2,3,4,5,6,7,8,9,10,11]⟩,⟨16,4,7,5,560000000,2085000640,640000000,[1,2,2,3,4,5,6,7,8,9,10,11,12]⟩,⟨16,4,1,6,0,2000000640,640000000,[1,2,2,3,4,5,6,7,8,9]⟩,⟨16,4,2,6,0,2080000640,640000000,[1,2,2,3,4,5,6,7,8,9]⟩,⟨16,4,3,6,0,2160000640,640000000,[1,2,2,3,4,5,6,7,8,9]⟩,⟨16,4,4,6,208000000,2110000640,640000000,[1,2,2,3,4,5,6,7,8,9,10]⟩,⟨16,4,5,6,352000000,2100000640,640000000,[1,2,2,3,4,5,6,7,8,9,10,11]⟩]
theorem smw7Pass : smw7.all checkW=true := by decide +kernel
#print axioms smw7Pass
def smw8 : List Witness := [⟨16,4,6,6,512000000,2080000640,640000000,[1,2,2,3,4,5,6,7,8,9,10,11,12]⟩,⟨19,10,1,5,0,2640000760,760000000,[1,2,2,3,4,5,6,7,8,9,10,11,12,13,14]⟩,⟨19,10,2,5,0,2720000760,760000000,[1,2,2,3,4,5,6,7,8,9,10,11,12,13,14]⟩,⟨19,10,3,5,0,2800000760,760000000,[1,2,2,3,4,5,6,7,8,9,10,11,12,13,14]⟩,⟨19,10,4,5,0,2880000760,760000000,[1,2,2,3,4,5,6,7,8,9,10,11,12,13,14]⟩,⟨19,10,5,5,0,2960000760,760000000,[1,2,2,3,4,5,6,7,8,9,10,11,12,13,14]⟩,⟨19,10,6,5,19000000,3025000760,760000000,[1,2,2,3,4,5,6,7,8,9,10,11,12,13,14]⟩,⟨19,10,7,5,133000000,3015000760,760000000,[1,2,2,3,4,5,6,7,8,9,10,11,12,13,14]⟩,⟨19,10,8,5,266000000,2990000760,760000000,[1,2,2,3,4,5,6,7,8,9,10,11,12,13,14]⟩]
theorem smw8Pass : smw8.all checkW=true := by decide +kernel
#print axioms smw8Pass
def smallW : List Witness := smw0++smw1++smw2++smw3++smw4++smw5++smw6++smw7++smw8
theorem smallWPass : smallW.all checkW=true := by simp only [smallW,List.all_append,smw0Pass,smw1Pass,smw2Pass,smw3Pass,smw4Pass,smw5Pass,smw6Pass,smw7Pass,smw8Pass,Bool.and_true]
def expectedSmall : List (ℕ×ℕ×ℕ×ℕ) := ResidueTable.finalResidue.flatMap fun q => let (d,p,m0,r):=q; (List.range' 1 (m0-1)).map fun m=>(d,p,m,r)
theorem smallWRoster : smallW.map quad=expectedSmall := by decide +kernel
theorem small_witness_exists {d p m0 rho m : ℕ} (hr : (d,p,m0,rho)∈ResidueTable.finalResidue) (hm : 1≤m) (hm0 : m<m0) : ∃ w : Witness,w.d=d ∧ w.p=p ∧ w.m=m ∧ w.rho=rho ∧ checkW w=true := by
  have hh : (d,p,m,rho)∈expectedSmall := by
    unfold expectedSmall
    apply List.mem_flatMap.mpr
    refine ⟨(d,p,m0,rho),hr,?_⟩
    apply List.mem_map.mpr
    exact ⟨m,List.mem_range'_1.mpr (by omega),rfl⟩
  rw [←smallWRoster] at hh
  obtain ⟨w,hw,heq⟩ := List.mem_map.mp hh
  simp only [quad,Prod.mk.injEq] at heq
  exact ⟨w,heq.1,heq.2.1,heq.2.2.1,heq.2.2.2,List.all_eq_true.mp smallWPass w hw⟩
#print axioms smallWPass
#print axioms smallWRoster
#print axioms small_witness_exists
end RefinedCheck

open GraphClassRows HubEndpointCheck
namespace HubIntegrated
theorem hub_le_no_lt {n d p m ρ L : ℕ}
    (hd : 4≤d) (hp : 2≤p) (hp' : p≤d)
    (hpar : (d*p)%2=0) (hρ : 1≤ρ) (hmpos : 1≤m)
    (hS : m+ρ<sFor d p) (hcond : p*(d+1-p)≤ρ*(2*p+ρ-1))
    (hLL : L≤p+ρ)
    (A : Fin n→Fin n→Bool) (isD : Fin n→Bool)
    (hl : ∀ x,A x x=false) (hs : ∀ x y,A x y=A y x)
    (he : (edgeSet A).card+2=d+L+m)
    (hD : ∑ x,indicator (isD x=true)=d)
    (hL : ∑ x,indicator (isD x=false)=L)
    (hDeg : ∀ x, if isD x then 2≤GraphClassRows.d A x ∧ GraphClassRows.d A x≤m+ρ else
      1≤GraphClassRows.d A x ∧ GraphClassRows.d A x≤p+ρ-1)
    (hNeed : ∀ x,isD x=true → d+p-1≤∑ v,indicator (A x v=true)*GraphClassRows.d A v) : False := by
  have hr : ρ<sFor d p := by omega
  by_cases H : 39≤d
  · exact hub_le_no_high H hp hp' hpar hρ hmpos hS.le hcond hLL A isD hl hs he hD hL hDeg hNeed
  · by_cases hg : good d p (sFor d p) ρ=true
    · exact good_le_no hg hS.le hLL A isD hl hs he hD hL hDeg hNeed
    · have hb : good d p (sFor d p) ρ=false := Bool.eq_false_of_not_eq_true hg
      have hmem := mem_smallRoster hd (show d≤38 by omega) hp hp' hρ hr hpar hcond hb
      rw [roster_eq] at hmem
      let m0:=sFor d p-ρ
      change (d,p,m0,ρ)∈HubEndpointCheck.frozen at hmem
      have hml : m<m0 := by dsimp [m0]; omega
      have hw : ∃ w : RefinedCheck.Witness,w.d=d ∧ w.p=p ∧ w.m=m ∧ w.rho=ρ ∧ RefinedCheck.checkW w=true := by
        by_cases hfinal : (d,p,m0,ρ)∈ResidueTable.finalResidue
        · exact RefinedCheck.small_witness_exists hfinal hmpos hml
        · exact RefinedCheck.witness_exists hmem hfinal hmpos hml.le
      obtain ⟨w,wd,wp,wm,wr,wok⟩:=hw
      unfold RefinedCheck.checkW at wok
      rw [wd,wp,wm,wr] at wok
      exact RefinedCheck.refined_le_no wok A isD hl hs he hLL hD hL hDeg hNeed
#print axioms hub_le_no_lt

theorem hub_le_no_exceptPad {n d p m ρ L : ℕ}
    (hd : 4≤d) (hp : 2≤p) (hp' : p≤d)
    (hpar : (d*p)%2=0) (hρ : 1≤ρ) (hmpos : 1≤m)
    (hS : m+ρ≤sFor d p) (hcond : p*(d+1-p)≤ρ*(2*p+ρ-1))
    (hLL : L≤p+ρ) (hne : (d,p,m,ρ)≠(4,3,2,1))
    (hcover : L=p+ρ ∨ m+ρ<sFor d p ∨ (d,p,m,ρ)∉ResidueTable.finalResidue)
    (A : Fin n→Fin n→Bool) (isD : Fin n→Bool)
    (hl : ∀ x,A x x=false) (hs : ∀ x y,A x y=A y x)
    (hconn : ∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b)
    (he : (edgeSet A).card+2=d+L+m)
    (hD : ∑ x,indicator (isD x=true)=d)
    (hL : ∑ x,indicator (isD x=false)=L)
    (hDeg : ∀ x, if isD x then 2≤GraphClassRows.d A x ∧ GraphClassRows.d A x≤m+ρ else
      1≤GraphClassRows.d A x ∧ GraphClassRows.d A x≤p+ρ-1)
    (hNeed : ∀ x,isD x=true → d+p-1≤∑ v,indicator (A x v=true)*GraphClassRows.d A v) : False := by
  by_cases hlt : m+ρ<sFor d p
  · exact hub_le_no_lt hd hp hp' hpar hρ hmpos hlt hcond hLL A isD hl hs he hD hL hDeg hNeed
  · have hEq : m+ρ=sFor d p := by omega
    have hr : ρ<sFor d p := by omega
    by_cases hlEq : L=p+ρ
    · have hn : d+L=n := by
        rw [←hD,←hL,←Finset.sum_add_distrib]
        have h : (∑ x : Fin n,(indicator (isD x=true)+indicator (isD x=false)))=∑ _ : Fin n,(1:ℕ) := by
          apply Finset.sum_congr rfl
          intro x _
          cases isD x <;> simp [indicator]
        rw [h]; simp
      have he' : (edgeSet A).card=d+p+ρ+m-2 := by omega
      have hn' : d+p+ρ+m-2+2=n+m := by omega
      exact allHubNo hd hp hp' hpar hρ hmpos hEq hcond hne A isD hl hs hconn he' hn' hD (hL.trans hlEq) hDeg hNeed
    · by_cases H : 39≤d
      · exact hub_le_no_high H hp hp' hpar hρ hmpos hS hcond hLL A isD hl hs he hD hL hDeg hNeed
      · by_cases hg : good d p (sFor d p) ρ=true
        · exact good_le_no hg hS hLL A isD hl hs he hD hL hDeg hNeed
        · have hb : good d p (sFor d p) ρ=false := Bool.eq_false_of_not_eq_true hg
          have hmem := mem_smallRoster hd (show d≤38 by omega) hp hp' hρ hr hpar hcond hb
          rw [roster_eq] at hmem
          have hm0 : sFor d p-ρ=m := by omega
          rw [hm0] at hmem
          have hf : (d,p,m,ρ)∉ResidueTable.finalResidue := by rcases hcover with h|h|h; exact (hlEq h).elim; exact (hlt h).elim; exact h
          obtain ⟨w,wd,wp,wm,wr,wok⟩ := RefinedCheck.witness_exists hmem hf hmpos (le_refl m)
          unfold RefinedCheck.checkW at wok
          rw [wd,wp,wm,wr] at wok
          exact RefinedCheck.refined_le_no wok A isD hl hs he hLL hD hL hDeg hNeed
#print axioms hub_le_no_exceptPad
end HubIntegrated
