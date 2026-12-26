import RefinedCheckSound
import RefinedHub
open GraphClassRows HubDischarge RefinedHub
namespace RefinedCheck
noncomputable section
def floorR (D L : ℕ) (A C den : ℤ) (k : ℕ) : ℝ :=
  (fnum D L A C den k:ℝ)/((den:ℝ)*k)
theorem floor_left {D L : ℕ} {A C den : ℤ} {k : ℕ}
    (hd : 0<den) (hk : 1≤k) (hL : k≤L) :
    floorR D L A C den k≤1-((A:ℝ)/den)/(k:ℝ) := by
  have hi : fnum D L A C den k≤den*k-A := by
    unfold fnum
    rw [ite_eq_left hL]
    exact min_le_left _ _
  have hr : (fnum D L A C den k:ℝ)≤(den:ℝ)*k-A := by exact_mod_cast hi
  have hp : 0<(den:ℝ) := by exact_mod_cast hd
  have hk0 : 0<(k:ℝ) := by exact_mod_cast hk
  have he : ((den:ℝ)*k-A)/((den:ℝ)*k)=1-((A:ℝ)/den)/(k:ℝ) := by
    field_simp
  rw [←he]
  exact div_le_div_of_nonneg_right hr (by positivity)
theorem floor_rightHigh {D L : ℕ} {A C den : ℤ} {k : ℕ}
    (hd : 0<den) (hk : 4≤k) (hD : k≤D) :
    floorR D L A C den k≤1-((C:ℝ)/den)/(k:ℝ) := by
  have hi : fnum D L A C den k≤den*k-C := by
    unfold fnum
    rw [ite_eq_left (show 4≤k ∧ k≤D from ⟨hk,hD⟩)]
    exact min_le_right _ _
  have hr : (fnum D L A C den k:ℝ)≤(den:ℝ)*k-C := by exact_mod_cast hi
  have hp : 0<(den:ℝ) := by exact_mod_cast hd
  have hk0 : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have he : ((den:ℝ)*k-C)/((den:ℝ)*k)=1-((C:ℝ)/den)/(k:ℝ) := by
    field_simp
  rw [←he]
  exact div_le_div_of_nonneg_right hr (by positivity)
theorem floor_rightLow {D L : ℕ} {A C den : ℤ} {k : ℕ}
    (hd : 0<den) (hk : 2≤k) (hk3 : k≤3) (hD : k≤D) :
    floorR D L A C den k≤0 := by
  have hi : fnum D L A C den k≤0 := by
    unfold fnum
    simp only [ite_eq_right (by omega : ¬(4≤k ∧ k≤D)),ite_eq_left (show 2≤k ∧ k≤min 3 D from ⟨hk,le_min hk3 hD⟩)]
    exact min_le_right _ _
  have hr : (fnum D L A C den k:ℝ)≤0 := by exact_mod_cast hi
  have hp : 0<(den:ℝ) := by exact_mod_cast hd
  exact div_nonpos_of_nonpos_of_nonneg hr (by positivity)
theorem pair_real {D L N : ℕ} {A C den : ℤ} {ks : List ℕ}
    (hd : 0<den) (h : pairOK D L N A C den ks=true) {a b : ℕ}
    (ha1 : 1≤a) (haM : a≤max D L) (hb1 : 1≤b) (hbM : b≤max D L)
    (hab : N≤a+b) :
    (C:ℝ)/den-2≤floorR D L A C den a+floorR D L A C den b := by
  have hi := pairOK_sound h ha1 haM hb1 hbM hab
  have hr : ((C:ℝ)-2*den)*a*b≤(fnum D L A C den a:ℝ)*b+(fnum D L A C den b:ℝ)*a := by exact_mod_cast hi
  have hp : 0<(den:ℝ) := by exact_mod_cast hd
  have ha : 0<(a:ℝ) := by exact_mod_cast ha1
  have hb : 0<(b:ℝ) := by exact_mod_cast hb1
  have hL : (C:ℝ)/den-2=(((C:ℝ)-2*den)*a*b)/((den:ℝ)*a*b) := by field_simp
  have hR : floorR D L A C den a+floorR D L A C den b=
      ((fnum D L A C den a:ℝ)*b+(fnum D L A C den b:ℝ)*a)/((den:ℝ)*a*b) := by
    unfold floorR
    field_simp
  rw [hL,hR]
  exact div_le_div_of_nonneg_right hr (by positivity)
theorem triple_real {D L N : ℕ} {A C den : ℤ} {ks : List ℕ}
    (hd : 0<den) (hm : minOK D L A C den ks=true) (h : pairOK D L N A C den ks=true) {a b e : ℕ}
    (ha1 : 1≤a) (haM : a≤max D L) (hb1 : 1≤b) (hbM : b≤max D L)
    (he1 : 1≤e) (heM : e≤max D L) (hab : N≤a+b+e) :
    (C:ℝ)/den-3≤floorR D L A C den a+floorR D L A C den b+floorR D L A C den e := by
  have hi := tripleOK_sound hm h ha1 haM hb1 hbM he1 heM hab
  have hr : ((C:ℝ)-3*den)*a*b*e≤(fnum D L A C den a:ℝ)*b*e+(fnum D L A C den b:ℝ)*a*e+(fnum D L A C den e:ℝ)*a*b := by exact_mod_cast hi
  have hp : 0<(den:ℝ) := by exact_mod_cast hd
  have ha : 0<(a:ℝ) := by exact_mod_cast ha1
  have hb : 0<(b:ℝ) := by exact_mod_cast hb1
  have he : 0<(e:ℝ) := by exact_mod_cast he1
  have hL : (C:ℝ)/den-3=(((C:ℝ)-3*den)*a*b*e)/((den:ℝ)*a*b*e) := by field_simp
  have hR : floorR D L A C den a+floorR D L A C den b+floorR D L A C den e=
      ((fnum D L A C den a:ℝ)*b*e+(fnum D L A C den b:ℝ)*a*e+(fnum D L A C den e:ℝ)*a*b)/((den:ℝ)*a*b*e) := by
    unfold floorR
    field_simp
  rw [hL,hR]
  exact div_le_div_of_nonneg_right hr (by positivity)
#print axioms floor_left
#print axioms floor_rightHigh
#print axioms floor_rightLow
#print axioms pair_real
#print axioms triple_real

theorem refined_no {n d p m ρ : ℕ} {A C den : ℤ} {ks : List ℕ}
    (hv : valid d p m ρ A C den ks=true)
    (G : Fin n→Fin n→Bool) (isD : Fin n→Bool)
    (hl : ∀ x,G x x=false) (hs : ∀ x y,G x y=G y x)
    (he : (edgeSet G).card+2=d+p+ρ+m)
    (hD : ∑ x,indicator (isD x=true)=d)
    (hL : ∑ x,indicator (isD x=false)=p+ρ)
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
  have hLR : (∑ x,(indicator (isD x=false):ℝ))=(p:ℝ)+ρ := by exact_mod_cast hL
  have hr : (∑ x,(degree G x:ℝ))=2*((edgeSet G).card:ℝ) := by
    simp_rw [degree_eq]
    exact_mod_cast degreeSumEdges G hs hl
  rw [hleft,hDR,hLR,hr] at H
  have heR : ((edgeSet G).card:ℝ)+2=(d:ℝ)+p+ρ+m := by exact_mod_cast he
  have H' : c*d+lam*(p+ρ)≤2*((d:ℝ)+p+ρ+m-2) := by linarith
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
#print axioms refined_no
end
end RefinedCheck
