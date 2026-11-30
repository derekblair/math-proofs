
namespace AgrawalIV1
open Real Set
open scoped BigOperators

def curvatureErr0 (N l u r : ℕ) (m : ℕ → ℕ) : ℕ :=
  ceilDivNat (rateScaled r*(u-l)^2*4*curveHeadNum N l u l u r m) (N*549755813888)

def curvatureErr1 (N l u r : ℕ) (m : ℕ → ℕ) : ℕ :=
  ceilDivNat (rateScaled r*(u-l)^2*curveFirstNum N l u r m) (l^2*524288)

def curvatureNumerator (N l u r : ℕ) (m : ℕ → ℕ) : ℕ :=
  max (curveHeadNum N l u l l r m) (curveHeadNum N l u u u r m) +
    65536 + curvatureErr0 N l u r m + curvatureErr1 N l u r m

private theorem cast_div_le_ceil (p d : ℕ) (hd : 0<d) :
    (p:ℝ)/(d:ℝ) ≤ (ceilDivNat p d:ℝ) := by
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  apply (div_le_iff₀ hdR).2
  exact_mod_cast le_ceilDivNat_mul p d hd

theorem finiteFitHead_le_curvature_num (L N l u r : ℕ) (m : ℕ → ℕ) {q : ℝ}
    (hA : ∀ k < min N 1599+1, selfModeCap L k ≤ (m k:ℝ)/(2:ℝ)^40)
    (hl : 0<l) (hlu : l<u) (hN : 0<N) (hu : u≤512*N)
    (hqL : (l:ℝ)/1024≤q) (hqU : q≤(u:ℝ)/1024) :
    finiteFitHead L N (rateLo r) q+(1/2:ℝ)^64 ≤
      (curvatureNumerator N l u r m:ℝ)/(2:ℝ)^80 := by
  let a := rateLo r
  let x := (l:ℝ)/1024
  let y := (u:ℝ)/1024
  let D : ℝ := (2:ℝ)^80
  let A₀ := curveHeadNum N l u l u r m
  let A₁ := curveFirstNum N l u r m
  let Tn := max (curveHeadNum N l u l l r m) (curveHeadNum N l u u u r m)
  have hx : 0<x := by dsimp [x]; positivity
  have hxy : x<y := by
    exact (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<1024)).2 (by exact_mod_cast hlu)
  have hy : 0<y := hx.trans hxy
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hyN : y ≤ (N:ℝ)/2 := by
    have h : (u:ℝ) ≤ 512*(N:ℝ) := by exact_mod_cast hu
    dsimp [y]
    linarith
  have huN : u<1024*N := by omega
  have hlN : l<1024*N := hlu.trans huN
  have ha : 0≤a := by dsimp [a]; rw [rateLo_eq_scaled]; positivity
  have h0 (t : ℝ) (ht : t∈Icc x y) : finiteFitHead L N a t≤(A₀:ℝ)/D :=
    finiteFitHead_le_num L N l u l u r m hA (hx.trans_le ht.1) ht.1 ht.2 huN
  have h1 (t : ℝ) (ht : t∈Icc x y) : finiteFitFirst L N a t≤(A₁:ℝ)/D :=
    finiteFitFirst_le_num L N l u r m hA (hx.trans_le ht.1) ht.1 ht.2 huN
  have hxl : finiteFitHead L N a x≤(Tn:ℝ)/D :=
    (finiteFitHead_le_num L N l u l l r m hA hx le_rfl le_rfl hlN).trans
      (div_le_div_of_nonneg_right (by dsimp [Tn]; exact_mod_cast le_max_left _ _) (by positivity))
  have hyr : finiteFitHead L N a y≤(Tn:ℝ)/D :=
    (finiteFitHead_le_num L N l u u u r m hA hy le_rfl le_rfl huN).trans
      (div_le_div_of_nonneg_right (by dsimp [Tn]; exact_mod_cast le_max_right _ _) (by positivity))
  have hK (k : ℕ) (hk : k∈Finset.range (min N 1599+1)) : (k:ℝ)≤N := by
    have e := Finset.mem_range.mp hk
    exact_mod_cast (show k≤N by omega)
  have big := finite_curvature_chord (Finset.range (min N 1599+1)) (selfModeCap L)
    hn hx hxy hyN hqL hqU ha (by positivity) (by positivity)
    hK (fun k _ => selfModeCap_nonneg L k) h0 h1 hxl hyr
  change finiteFitHead L N a q ≤ (Tn:ℝ)/D + a*((A₁:ℝ)/D/x^2+4*((A₀:ℝ)/D)/N)*(y-x)^2/8 at big
  have hr : a=(rateScaled r:ℝ)/(2:ℝ)^16 := rateLo_eq_scaled r
  have hw : ((u-l:ℕ):ℝ)=(u:ℝ)-l := Nat.cast_sub hlu.le
  have he₀ : a*(4*((A₀:ℝ)/D)/(N:ℝ))*(y-x)^2/8 =
      ((rateScaled r*(u-l)^2*4*A₀:ℕ):ℝ)/((N*549755813888:ℕ):ℝ)/D := by
    dsimp [x,y]
    rw [hr]
    push_cast
    rw [hw]
    ring
  have he₁ : a*((A₁:ℝ)/D/x^2)*(y-x)^2/8 =
      ((rateScaled r*(u-l)^2*A₁:ℕ):ℝ)/((l^2*524288:ℕ):ℝ)/D := by
    dsimp [x,y]
    rw [hr]
    push_cast
    rw [hw]
    ring
  have hE₀ := div_le_div_of_nonneg_right
    (cast_div_le_ceil (rateScaled r*(u-l)^2*4*A₀) (N*549755813888) (by positivity)) (by positivity : 0≤D)
  have hE₁ := div_le_div_of_nonneg_right
    (cast_div_le_ceil (rateScaled r*(u-l)^2*A₁) (l^2*524288) (by positivity)) (by positivity : 0≤D)
  rw [←he₀] at hE₀
  rw [←he₁] at hE₁
  have hsplit : a*((A₁:ℝ)/D/x^2+4*((A₀:ℝ)/D)/N)*(y-x)^2/8 =
     a*(4*((A₀:ℝ)/D)/N)*(y-x)^2/8 + a*((A₁:ℝ)/D/x^2)*(y-x)^2/8 := by ring
  rw [hsplit] at big
  unfold curvatureNumerator curvatureErr0 curvatureErr1
  simp only [Nat.cast_add,Nat.cast_ofNat]
  have ht : (1/2:ℝ)^64=65536/D := by dsimp [D]; norm_num
  rw [ht]
  change finiteFitHead L N a q+65536/D ≤
    ((Tn:ℝ)+65536+(ceilDivNat (rateScaled r*(u-l)^2*4*A₀) (N*549755813888):ℝ)+
      (ceilDivNat (rateScaled r*(u-l)^2*A₁) (l^2*524288):ℝ))/D
  rw [add_div,add_div,add_div]
  linarith only [big,hE₀,hE₁]

#print axioms finiteFitHead_le_curvature_num
end AgrawalIV1
