
namespace AgrawalIV1
open Real

def finiteSharpRoot (L : ℕ) : ℕ :=
  (262144*L*(L-1600)).sqrt

def finiteSharpCap (L N : ℕ) : ℕ :=
  min (N*512) (min (800*1024) (if L<1600 then 800*1024 else L*512-finiteSharpRoot L))

theorem finiteSharpCap_sound {L N n : ℕ} {p : ℝ} (hLpos : 0<L) (hL : L≤n) (hN : n≤N)
    (hp : 0<p) (hp₂ : p≤1/2) (hvar : (n:ℝ)*p*(1-p)≤400) :
    (n:ℝ)*p ≤ (finiteSharpCap L N:ℝ)/1024 := by
  have hnr : 0<(n:ℝ) := by exact_mod_cast hLpos.trans_le hL
  have hLr : 0<(L:ℝ) := by exact_mod_cast hLpos
  have hLn : (L:ℝ)≤n := by exact_mod_cast hL
  have hnN : (n:ℝ)≤N := by exact_mod_cast hN
  let q := (n:ℝ)*p
  have hq : 0<q := mul_pos hnr hp
  have hy : q≤(n:ℝ)/2 := by dsimp [q]; nlinarith [mul_nonneg hnr.le (sub_nonneg.2 hp₂)]
  have hqp : q/(n:ℝ)=p := by dsimp [q]; field_simp [hnr.ne']
  have hv : q*(1-q/(n:ℝ))≤400 := by rwa [hqp]
  have h800 := (sparse_intensity_caps hnr hq.le hy hv).1
  change q≤(finiteSharpCap L N:ℝ)/1024
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<1024)).2
  unfold finiteSharpCap
  push_cast
  apply le_min (by linarith)
  apply le_min (by linarith)
  by_cases h : L<1600
  · rw [if_pos h]
    push_cast
    linarith only [h800]
  rw [if_neg h]
  have hLo : 1600≤L := by omega
  have hLoR : (1600:ℝ)≤L := by exact_mod_cast hLo
  have hLq : q ≤ (L:ℝ)/2 := by linarith
  have hcomp := div_le_div_of_nonneg_left hq.le hLr hLn
  have hnew := (mul_le_mul_of_nonneg_left (show 1-q/(L:ℝ)≤1-q/(n:ℝ) by linarith) hq.le).trans hv
  have hx : q*((L:ℝ)-q)≤400*(L:ℝ) := by
    apply (div_le_iff₀ hLr).1
    have hEq : q*((L:ℝ)-q)/(L:ℝ) = q*(1-q/(L:ℝ)) := by field_simp [hLr.ne']
    rw [hEq]
    exact hnew
  have hsq : (finiteSharpRoot L)^2≤262144*L*(L-1600) := Nat.sqrt_le' _
  have hh : (finiteSharpRoot L:ℝ)^2 ≤ 262144*(L:ℝ)*((L:ℝ)-1600) := by
    have e : ((finiteSharpRoot L:ℝ))^2 ≤ (262144*L*(L-1600):ℕ) := by exact_mod_cast hsq
    push_cast [Nat.cast_sub hLo] at e
    exact e
  have hnon : 0≤1024*((L:ℝ)/2-q) := by linarith
  have hcompSq : (finiteSharpRoot L:ℝ)^2≤(1024*((L:ℝ)/2-q))^2 := by
    nlinarith only [hh,hx]
  have hroot : (finiteSharpRoot L:ℝ) ≤ 1024*((L:ℝ)/2-q) := by
    have hR : (0:ℝ)≤finiteSharpRoot L := Nat.cast_nonneg _
    exact (sq_le_sq₀ hR hnon).1 hcompSq
  have hrootNat : finiteSharpRoot L≤L*512 := by
    exact_mod_cast (show (finiteSharpRoot L:ℝ)≤(L:ℝ)*512 by linarith)
  rw [Nat.cast_sub hrootNat]
  push_cast
  linarith

#print axioms finiteSharpCap_sound
end AgrawalIV1
