
namespace AgrawalIV1
open Real

theorem signedFastLower_clipped_sound {d r s J : ℕ} {D : ℝ}
    (hs : 0<s) (hD : (signedGrid:ℝ)*D ≤ d)
    (hJ : 32768 < signedScaledLowerIndex J r s) :
    (signedFastLower (signedScaledLowerIndex (min J d) r s):ℝ)/(signedScale:ℝ)
      ≤ exp (-((r:ℝ)/(s:ℝ))*D) := by
  by_cases h : d≤J
  · rw [min_eq_right h]
    have hx := signedScaledLowerIndex_sound (r:=r) hs hD
    simpa only [neg_mul] using signedFastLower_sound hx
  · have h' : J≤d := by omega
    rw [min_eq_left h',signedFastLower,if_neg (not_le.mpr hJ),Nat.cast_zero,zero_div]
    exact (exp_pos _).le


/-- Upper deviance endpoint saturation at 2^63 is safe. In that case
we discard the baseline altogether, exactly as in the directed checker. -/
theorem signedFastGridBlock_clipped_sound {D M : ℝ} {m dlo dhi r s : ℕ}
    (hs : 0 < s) (hrs : r ≤ s) (h8 : s ≤ 8*(s-r)) (hD : 0 ≤ D)
    (hm₀ : 0 ≤ M) (hm : M ≤ (m:ℝ)/(signedScale:ℝ))
    (hlo : (dlo:ℝ) ≤ (signedGrid:ℝ)*D) (hhi : (signedGrid:ℝ)*D ≤ dhi) :
    M*(exp (-((r:ℝ)/(s:ℝ))*D)-exp (-D)) ≤
      (signedFastGridBlock m (signedUpperIndex (min (2^63) dlo) r s)
        (signedScaledLowerIndex (min (2^63) dhi) (s-r) s):ℝ)/(signedScale:ℝ) := by
  let u := signedUpperIndex (min (2^63) dlo) r s
  let l := signedScaledLowerIndex (min (2^63) dhi) (s-r) s
  let a : ℝ := (r:ℝ)/(s:ℝ)
  have hsR : 0 < (s:ℝ) := by exact_mod_cast hs
  have ha : a ≤ 1 := (div_le_one hsR).2 (by exact_mod_cast hrs)
  have he : ((s-r:ℕ):ℝ)/(s:ℝ) = 1-a := by
    rw [Nat.cast_sub hrs,sub_div,div_self hsR.ne']
  have lo : ((min (2^63) dlo:ℕ):ℝ) ≤ (signedGrid:ℝ)*D := by
    exact (show ((min (2^63) dlo:ℕ):ℝ) ≤ (dlo:ℝ) by
      exact_mod_cast min_le_right (2^63) dlo).trans hlo
  have hU := signedFastUpper_sound (signedUpperIndex_sound (r:=r) hs lo)
  rw [show -(a*D) = -a*D by ring] at hU
  have hL := signedFastLower_clipped_sound (r:=s-r) hs hhi (signedLowerIndex_sentinel hs h8)
  change (signedFastLower l:ℝ)/(signedScale:ℝ) ≤ exp (-(((s-r:ℕ):ℝ)/(s:ℝ))*D) at hL
  rw [he] at hL
  have hF : 0 < (signedScale:ℝ) := by norm_num [signedScale]
  have h2 : 1-exp (-(1-a)*D) ≤
      ((signedScale-signedFastLower l:ℕ):ℝ)/(signedScale:ℝ) := by
    rw [Nat.cast_sub (signedFastLower_le_scale l),sub_div,div_self hF.ne']
    linarith only [hL]
  have hN : 0 ≤ 1-exp (-(1-a)*D) := by
    rw [sub_nonneg,exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hD
  have hW := (mul_le_mul hU h2 hN (show 0≤(signedFastUpper u:ℝ)/(signedScale:ℝ) by positivity)).trans
    (signedRoundUpper_sound (signedFastUpper u) (signedScale-signedFastLower l))
  rw [signed_factorization]
  let b := signedRoundUpper (signedFastUpper u) (signedScale-signedFastLower l)
  have hh := (mul_le_mul_of_nonneg_left hW hm₀).trans
    (mul_le_mul_of_nonneg_right hm (show 0≤(b:ℝ)/(signedScale:ℝ) by positivity))
  exact hh.trans (signedRoundUpper_sound m b)

#print axioms signedFastGridBlock_clipped_sound
end AgrawalIV1

namespace AgrawalIV1
open Real

def signedLeftRaw (x y u v : ℕ) : ℕ×ℕ :=
  (if v*1024< x then (signedPoissonRaw v x).1 else 0,(signedPoissonRaw u y).2)
def signedRightRaw (x y u v : ℕ) : ℕ×ℕ :=
  (if y< u*1024 then (signedPoissonRaw u y).1 else 0,(signedPoissonRaw v x).2)

theorem signedLeftRaw_sound {x y u v k : ℕ} {q : ℝ}
    (hx : 0< x) (hxy : x≤ y) (hl : (x:ℝ)/1024≤ q) (hr : q≤(y:ℝ)/1024)
    (huk : u≤ k) (hkv : k≤ v) (hkq : (k:ℝ)≤ q) :
    ((signedLeftRaw x y u v).1:ℝ) ≤ (signedGrid:ℝ)*poissonDev k q ∧
    (signedGrid:ℝ)*poissonDev k q ≤ ((signedLeftRaw x y u v).2:ℝ) := by
  have hy : 0< y := hx.trans_le hxy
  have hX : 0 < (x:ℝ)/1024 := by
    have H : 0 < (x:ℝ) := by exact_mod_cast hx
    positivity
  have hu : (u:ℝ)≤ k := by exact_mod_cast huk
  have hkvR : (k:ℝ)≤ v := by exact_mod_cast hkv
  have hk : 0≤(k:ℝ) := by positivity
  have hg : 0≤(signedGrid:ℝ) := by positivity
  have H := poissonDev_left_rectangle_upper hX hl hr (by positivity : 0≤(u:ℝ)) hu hkq
  have H' := mul_le_mul_of_nonneg_left H hg
  constructor
  · unfold signedLeftRaw
    simp only
    split
    · rename_i hv
      have hvR : (v:ℝ)*1024 ≤ (x:ℝ) := by exact_mod_cast hv.le
      have hvl : (v:ℝ) ≤ (x:ℝ)/1024 := (le_div_iff₀ (by norm_num)).2 hvR
      have HH := poissonDev_left_rectangle_lower hX hl hk hkvR hvl
      exact (signedPoissonRaw_sound (k:=v) hx).1.trans (mul_le_mul_of_nonneg_left HH hg)
    · simp only [Nat.cast_zero]
      exact mul_nonneg hg (poissonDev_nonneg hk (hX.trans_le hl))
  · exact H'.trans (signedPoissonRaw_sound (k:=u) hy).2

theorem signedRightRaw_sound {x y u v k : ℕ} {q : ℝ}
    (hx : 0< x) (hxy : x≤ y) (hl : (x:ℝ)/1024≤ q) (hr : q≤(y:ℝ)/1024)
    (huk : u≤ k) (hkv : k≤ v) (hqk : q≤(k:ℝ)) :
    ((signedRightRaw x y u v).1:ℝ) ≤ (signedGrid:ℝ)*poissonDev k q ∧
    (signedGrid:ℝ)*poissonDev k q ≤ ((signedRightRaw x y u v).2:ℝ) := by
  have hy : 0< y := hx.trans_le hxy
  have hX : 0 < (x:ℝ)/1024 := by
    have H : 0 < (x:ℝ) := by exact_mod_cast hx
    positivity
  have hu : (u:ℝ)≤ k := by exact_mod_cast huk
  have hkvR : (k:ℝ)≤ v := by exact_mod_cast hkv
  have hk : 0≤(k:ℝ) := by positivity
  have hg : 0≤(signedGrid:ℝ) := by positivity
  have H := poissonDev_right_rectangle_upper (r:=q) hX hl hqk hkvR
  have H' := mul_le_mul_of_nonneg_left H hg
  constructor
  · unfold signedRightRaw
    simp only
    split
    · rename_i hu0
      have huR : (y:ℝ) ≤ (u:ℝ)*1024 := by exact_mod_cast hu0.le
      have hru : (y:ℝ)/1024 ≤ (u:ℝ) := (div_le_iff₀ (by norm_num)).2 huR
      have HH := poissonDev_right_rectangle_lower hX hl hr hru hu
      exact (signedPoissonRaw_sound (k:=u) hy).1.trans (mul_le_mul_of_nonneg_left HH hg)
    · simp only [Nat.cast_zero]
      exact mul_nonneg hg (poissonDev_nonneg hk (hX.trans_le hl))
  · exact H'.trans (signedPoissonRaw_sound (k:=v) hx).2

#print axioms signedLeftRaw_sound
#print axioms signedRightRaw_sound
end AgrawalIV1

namespace AgrawalIV1
open Real

noncomputable def poissonSignedLeft (q a : ℝ) (k : ℕ) : ℝ :=
  if (k:ℝ)< q then poissonSignedWeight q a k else 0
noncomputable def poissonSignedRight (q a : ℝ) (k : ℕ) : ℝ :=
  if q<(k:ℝ) then poissonSignedWeight q a k else 0

def signedRectangleRow (x y r s : ℕ) (row : ℕ×ℕ×ℕ) (isRight : Bool) : ℕ :=
  let (u,v,m) := row
  let D := if isRight then signedRightRaw x y u v else signedLeftRaw x y u v
  let active := if isRight then decide (x< v*1024) else decide (u*1024< y)
  if active then signedFastGridBlock m (signedUpperIndex (min (2^63) D.1) r s)
    (signedScaledLowerIndex (min (2^63) D.2) (s-r) s) else 0

theorem signedRectLeft_bound {x y r s u v m k : ℕ} {q : ℝ}
    (hx : 0< x) (hxy : x≤ y) (hl : (x:ℝ)/1024≤ q) (hr : q≤(y:ℝ)/1024)
    (hs : 0< s) (hrs : r≤ s) (h8 : s≤ 8*(s-r)) (huk : u≤ k) (hkv : k≤ v)
    (hm : poissonMode u ≤ (m:ℝ)/(signedScale:ℝ)) :
    poissonSignedLeft q ((r:ℝ)/(s:ℝ)) k ≤
      (signedRectangleRow x y r s (u,v,m) false:ℝ)/(signedScale:ℝ) := by
  unfold poissonSignedLeft
  split
  · rename_i hkq
    have hk' : (u:ℝ) ≤ k := by exact_mod_cast huk
    have ha : u*1024< y := by
      exact_mod_cast (lt_div_iff₀ (by norm_num : (0:ℝ)< 1024)).1 ((hk'.trans_lt hkq).trans_le hr)
    have hD := signedLeftRaw_sound hx hxy hl hr huk hkv hkq.le
    have hQ : 0< q := (div_pos (by exact_mod_cast hx) (by norm_num)).trans_le hl
    have hm' := (poissonMode_antitone huk).trans hm
    have h := signedFastGridBlock_clipped_sound hs hrs h8
      (poissonDev_nonneg (by positivity : 0≤(k:ℝ)) hQ) (poissonMode_nonneg k) hm' hD.1 hD.2
    simpa [poissonSignedWeight,signedRectangleRow,ha] using h
  · positivity

theorem signedRectRight_bound {x y r s u v m k : ℕ} {q : ℝ}
    (hx : 0< x) (hxy : x≤ y) (hl : (x:ℝ)/1024≤ q) (hr : q≤(y:ℝ)/1024)
    (hs : 0< s) (hrs : r≤ s) (h8 : s≤ 8*(s-r)) (huk : u≤ k) (hkv : k≤ v)
    (hm : poissonMode u ≤ (m:ℝ)/(signedScale:ℝ)) :
    poissonSignedRight q ((r:ℝ)/(s:ℝ)) k ≤
      (signedRectangleRow x y r s (u,v,m) true:ℝ)/(signedScale:ℝ) := by
  unfold poissonSignedRight
  split
  · rename_i hqk
    have hk' : (k:ℝ) ≤ v := by exact_mod_cast hkv
    have ha : x< v*1024 := by
      exact_mod_cast (div_lt_iff₀ (by norm_num : (0:ℝ)< 1024)).1 ((hl.trans_lt hqk).trans_le hk')
    have hD := signedRightRaw_sound hx hxy hl hr huk hkv hqk.le
    have hQ : 0< q := (div_pos (by exact_mod_cast hx) (by norm_num)).trans_le hl
    have hm' := (poissonMode_antitone huk).trans hm
    have h := signedFastGridBlock_clipped_sound hs hrs h8
      (poissonDev_nonneg (by positivity : 0≤(k:ℝ)) hQ) (poissonMode_nonneg k) hm' hD.1 hD.2
    simpa [poissonSignedWeight,signedRectangleRow,ha] using h
  · positivity

#print axioms signedRectLeft_bound
#print axioms signedRectRight_bound
end AgrawalIV1

namespace AgrawalIV1
open Real BigOperators

theorem signedCountPartition_sum_add_tail {l stop : ℕ} {R : List (ℕ×ℕ×ℕ)}
    {f : ℕ→ℝ} {cap : (ℕ×ℕ×ℕ)→ℕ} (h : signedCountPartition l stop R)
    (hc : ∀ a ∈ R, ∀ k ∈ Finset.Ico a.1 (a.2.1+1),
      f k ≤ (cap a:ℝ)/(signedScale:ℝ)) :
    (∑ k ∈ Finset.Ico l stop, f k) ≤ (((R.map
      (fun a => (a.2.1-a.1+1)*cap a)).sum:ℕ):ℝ)/(signedScale:ℝ) := by
  induction R generalizing l with
  | nil =>
    have H : l=stop := h
    simp [H]
  | cons a R ih =>
    obtain ⟨u,v,m⟩ := a
    obtain ⟨he,hu,hv,hR⟩ := h
    subst l
    have hleft : ∀ k ∈ Finset.Icc u v, f k ≤ (cap (u,v,m):ℝ)/(signedScale:ℝ) := by
      intro k hk
      apply hc (u,v,m) (by simp) k
      simp only [Finset.mem_Icc] at hk
      exact Finset.mem_Ico.mpr ⟨hk.1,Nat.lt_succ_of_le hk.2⟩
    have hk : Finset.Ico u (v+1)=Finset.Icc u v := by
      ext j
      simp [Nat.lt_succ_iff]
    have hl := signedGrid_sum_Icc hleft
    have hr := ih hR (fun a hA ↦ hc a (List.mem_cons_of_mem _ hA))
    have hlen : v+1-u = v-u+1 := by omega
    rw [hlen] at hl
    have hm := add_le_add hl hr
    rw [←hk,Finset.sum_Ico_consecutive _ (by omega : u ≤ v+1) (by omega : v+1 ≤ stop)] at hm
    simpa only [List.map_cons,List.sum_cons,Nat.cast_add,add_div] using hm


theorem signedRectangleContribution_eq (x y r s u v m : ℕ) :
    signedRectangleContribution x y u v m r s =
      ((v-u+1)*signedRectangleRow x y r s (u,v,m) false,
        (v-u+1)*signedRectangleRow x y r s (u,v,m) true) := by
  unfold signedRectangleContribution signedRectangleRow signedLeftRaw signedRightRaw
  by_cases hb : u*1024< y <;> by_cases hc : x< v*1024 <;>
    by_cases hd : v*1024< x <;> by_cases he : y< u*1024 <;>
      simp [hb,hc,hd,he,Nat.succ_eq_add_one] <;> omega

theorem signedRectangleSum_eq (x y r s : ℕ) (rows : List (ℕ×ℕ×ℕ)) :
    signedRectangleSum x y r s rows =
      ((rows.map (fun a => (a.2.1-a.1+1)*signedRectangleRow x y r s a false)).sum,
       (rows.map (fun a => (a.2.1-a.1+1)*signedRectangleRow x y r s a true)).sum) := by
  let F : (ℕ×ℕ) → (ℕ×ℕ×ℕ) → (ℕ×ℕ) := fun b a =>
    (b.1+(signedRectangleContribution x y a.1 a.2.1 a.2.2 r s).1,
      b.2+(signedRectangleContribution x y a.1 a.2.1 a.2.2 r s).2)
  have aux (st : ℕ×ℕ) : rows.foldl F st =
      (st.1+(rows.map (fun a => (a.2.1-a.1+1)*signedRectangleRow x y r s a false)).sum,
       st.2+(rows.map (fun a => (a.2.1-a.1+1)*signedRectangleRow x y r s a true)).sum) := by
    induction rows generalizing st with
    | nil => cases st; rfl
    | cons h t ih =>
      obtain ⟨u,v,m⟩ := h
      rw [List.foldl_cons,ih]
      simp [F,signedRectangleContribution_eq,Nat.add_assoc]
  change rows.foldl F (0,0) = _
  simpa only [Prod.fst,Prod.snd,Nat.zero_add] using aux (0,0)

theorem signedRectangleSum_bounds {x y r s stop : ℕ} {R : List (ℕ×ℕ×ℕ)} {q : ℝ}
    (hx : 0< x) (hxy : x≤ y) (hl : (x:ℝ)/1024≤ q) (hr : q≤(y:ℝ)/1024)
    (hs : 0< s) (hrs : r≤ s) (h8 : s≤ 8*(s-r)) (hc : signedCountPartition 0 stop R)
    (hm : ∀ a ∈ R, poissonMode a.1 ≤ (a.2.2:ℝ)/(signedScale:ℝ)) :
    (∑ k ∈ Finset.Ico 0 stop, poissonSignedLeft q ((r:ℝ)/(s:ℝ)) k) ≤
      ((signedRectangleSum x y r s R).1:ℝ)/(signedScale:ℝ) ∧
    (∑ k ∈ Finset.Ico 0 stop, poissonSignedRight q ((r:ℝ)/(s:ℝ)) k) ≤
      ((signedRectangleSum x y r s R).2:ℝ)/(signedScale:ℝ) := by
  rw [signedRectangleSum_eq]
  constructor
  · apply signedCountPartition_sum_add_tail hc
    intro a ha k hk
    obtain ⟨u,v,m⟩ := a
    have h := Finset.mem_Ico.mp hk
    exact signedRectLeft_bound hx hxy hl hr hs hrs h8 h.1 (Nat.le_of_lt_succ h.2) (hm _ ha)
  · apply signedCountPartition_sum_add_tail hc
    intro a ha k hk
    obtain ⟨u,v,m⟩ := a
    have h := Finset.mem_Ico.mp hk
    exact signedRectRight_bound hx hxy hl hr hs hrs h8 h.1 (Nat.le_of_lt_succ h.2) (hm _ ha)

#print axioms signedRectangleContribution_eq
#print axioms signedRectangleSum_eq
#print axioms signedRectangleSum_bounds
end AgrawalIV1

namespace AgrawalIV1
open Real BigOperators

theorem signedRectangleSum_append (x y r s : ℕ) (R T : List (ℕ×ℕ×ℕ)) :
    signedRectangleSum x y r s (R++T) =
      ((signedRectangleSum x y r s R).1+(signedRectangleSum x y r s T).1,
        (signedRectangleSum x y r s R).2+(signedRectangleSum x y r s T).2) := by
  simp only [signedRectangleSum_eq,List.map_append,List.sum_append]

def tinyBoxRows : List (ℕ×ℕ×ℕ) := tinyBoxChunk0 ++ tinyBoxChunk1 ++ tinyBoxChunk2 ++ tinyBoxChunk3 ++ tinyBoxChunk4 ++ tinyBoxChunk5 ++ tinyBoxChunk6 ++ tinyBoxChunk7 ++ tinyBoxChunk8 ++ tinyBoxChunk9 ++ tinyBoxChunk10 ++ tinyBoxChunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem tinyBoxPartition : signedCountPartition 0 65537 tinyBoxRows := by decide +kernel

def signedCountRowModeOK (row : ℕ×ℕ×ℕ) : Bool := row.2.2 == poissonModeFastGrid row.1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tinyMode0 : tinyBoxChunk0.all signedCountRowModeOK = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tinyMode1 : tinyBoxChunk1.all signedCountRowModeOK = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tinyMode2 : tinyBoxChunk2.all signedCountRowModeOK = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tinyMode3 : tinyBoxChunk3.all signedCountRowModeOK = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tinyMode4 : tinyBoxChunk4.all signedCountRowModeOK = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tinyMode5 : tinyBoxChunk5.all signedCountRowModeOK = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tinyMode6 : tinyBoxChunk6.all signedCountRowModeOK = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tinyMode7 : tinyBoxChunk7.all signedCountRowModeOK = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tinyMode8 : tinyBoxChunk8.all signedCountRowModeOK = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tinyMode9 : tinyBoxChunk9.all signedCountRowModeOK = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tinyMode10 : tinyBoxChunk10.all signedCountRowModeOK = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tinyMode11 : tinyBoxChunk11.all signedCountRowModeOK = true := by decide +kernel

theorem tinyModeAll : tinyBoxRows.all signedCountRowModeOK = true := by
  simp only [tinyBoxRows,List.all_append,tinyMode0,tinyMode1,tinyMode2,tinyMode3,tinyMode4,tinyMode5,tinyMode6,tinyMode7,tinyMode8,tinyMode9,tinyMode10,tinyMode11,Bool.and_self]

theorem signedRowMode_of_check {a : ℕ×ℕ×ℕ} (h : signedCountRowModeOK a) :
    poissonMode a.1 ≤ (a.2.2:ℝ)/(signedScale:ℝ) := by
  unfold signedCountRowModeOK at h
  have he : a.2.2=poissonModeFastGrid a.1 := beq_iff_eq.mp h
  rw [he]
  exact poissonModeFastGrid_sound _

theorem tinyBoxFullSum : signedRectangleSum 16 32 1 169 tinyBoxRows = (2216979100048506,417332195422058810) := by
  simp only [tinyBoxRows,signedRectangleSum_append,tinyBoxCheck0,tinyBoxCheck1,tinyBoxCheck2,tinyBoxCheck3,tinyBoxCheck4,tinyBoxCheck5,tinyBoxCheck6,tinyBoxCheck7,tinyBoxCheck8,tinyBoxCheck9,tinyBoxCheck10,tinyBoxCheck11]

theorem tinyBoxSignedRateOne {q : ℝ} (h₀ : (1:ℝ)/64≤ q) (h₁ : q≤(1:ℝ)/32) :
    (∑ k ∈ Finset.Ico 0 65537, poissonSignedLeft q (1/169) k) ≤ (718782132905921217:ℝ)/(signedScale:ℝ) ∧
    (∑ k ∈ Finset.Ico 0 65537, poissonSignedRight q (1/169) k) ≤ (718782132905921217:ℝ)/(signedScale:ℝ) := by
  have T := signedRectangleSum_bounds (q:=q) (x:=16) (y:=32) (r:=1) (s:=169)
    (by decide) (by decide) (by norm_num; exact h₀) (by norm_num; exact h₁)
    (by decide) (by decide) (by decide) tinyBoxPartition
    (fun a ha => signedRowMode_of_check (List.all_eq_true.1 tinyModeAll a ha))
  rw [tinyBoxFullSum] at T
  have hL : (2216979100048506:ℝ)/(signedScale:ℝ) ≤ (718782132905921217:ℝ)/(signedScale:ℝ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    norm_num
  have hR : (417332195422058810:ℝ)/(signedScale:ℝ) ≤ (718782132905921217:ℝ)/(signedScale:ℝ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    norm_num
  simpa only [Nat.cast_one, Nat.cast_ofNat] using And.intro (T.1.trans hL) (T.2.trans hR)

#print axioms tinyBoxPartition
#print axioms tinyModeAll
#print axioms tinyBoxFullSum
#print axioms tinyBoxSignedRateOne
end AgrawalIV1
