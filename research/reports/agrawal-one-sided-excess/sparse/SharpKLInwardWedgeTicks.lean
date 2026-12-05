import SharpKLInwardWedgeRect
import SharpKLInwardKernelRect

namespace SharpKL
open Real Set SharpKL.Cover
set_option maxRecDepth 10000

def wedgeRateNumer48 (P Q k : ℕ) : Int × Int :=
  let L := logDirected48 (k*Q) P 17
  let base := (P:Int)*logScale48-(k:Int)*Q*logScale48
  ((k:Int)*Q*L.1+base,(k:Int)*Q*L.2+base)

theorem wedgeRateNumer48_sound {P Q k : ℕ} (hP : 0<P) (hQ : 0<Q)
    (hk : P≤k*Q) (hb : k*Q≤2^18*P) :
    let T := (logScale48:ℝ)*(Q:ℝ)*wedgePoissonRate (k:ℝ) ((P:ℝ)/(Q:ℝ))
    ((wedgeRateNumer48 P Q k).1:ℝ)≤T ∧ T≤((wedgeRateNumer48 P Q k).2:ℝ) := by
  let q := (P:ℝ)/(Q:ℝ)
  have hQr : (0:ℝ)<Q := by exact_mod_cast hQ
  have hPr : (0:ℝ)<P := by exact_mod_cast hP
  have hL := logDirected48_sound hP hk (fuel:=17) hb
  push_cast at hL
  have hEq : ((k:ℝ)*(Q:ℝ))/(P:ℝ)=(k:ℝ)/q := by
    dsimp [q]
    field_simp [hQr.ne',hPr.ne']
  rw [hEq] at hL
  have hm₀ := mul_le_mul_of_nonneg_left hL.1 (show 0≤(k:ℝ)*(Q:ℝ) by positivity)
  have hm₁ := mul_le_mul_of_nonneg_left hL.2 (show 0≤(k:ℝ)*(Q:ℝ) by positivity)
  have hProd : (Q:ℝ)*q=P := by dsimp [q]; field_simp [hQr.ne']
  unfold wedgeRateNumer48
  dsimp only
  push_cast
  change _ ≤ (logScale48:ℝ)*(Q:ℝ)*wedgePoissonRate (k:ℝ) q ∧
    (logScale48:ℝ)*(Q:ℝ)*wedgePoissonRate (k:ℝ) q≤_
  unfold wedgePoissonRate
  have h := congrArg (fun x : ℝ => (logScale48:ℝ)*x) hProd
  constructor <;> nlinarith only [hm₀,hm₁,h]

def wedgeLo48 (P Q A B k : ℕ) : ℕ :=
  if P≤k*Q then A*(wedgeRateNumer48 P Q k).1.toNat/(B*Q) else 0

def wedgeHi48 (P Q A B k : ℕ) : ℕ :=
  ceilDiv (A*(wedgeRateNumer48 P Q k).2.toNat) (B*Q) +
    ceilDiv (A*k^2*logScale48) (B*(2*(1024-k)))

theorem wedgeLo48_sound {P Q A B k : ℕ} (hP : 0<P) (hQ : 0<Q)
    (hB : 0<B) (hb : k*Q≤2^18*P) :
    (wedgeLo48 P Q A B k:ℝ)≤
      (logScale48:ℝ)*((A:ℝ)/(B:ℝ))*
        (if ((P:ℝ)/(Q:ℝ))≤(k:ℝ) then wedgePoissonRate (k:ℝ) ((P:ℝ)/(Q:ℝ)) else 0) := by
  have hQr : (0:ℝ)<Q := by exact_mod_cast hQ
  have hBr : (0:ℝ)<B := by exact_mod_cast hB
  have hPr : (0:ℝ)<P := by exact_mod_cast hP
  unfold wedgeLo48
  split
  · rename_i hk
    have hk₀ : (P:ℝ)/(Q:ℝ)≤k := (div_le_iff₀ hQr).2 (by exact_mod_cast hk)
    rw [if_pos hk₀]
    have hL := (wedgeRateNumer48_sound hP hQ hk hb).1
    have hZ := wedge_poisson_nonneg (div_pos hPr hQr) hk₀
    have hNat : ((wedgeRateNumer48 P Q k).1.toNat:ℝ)≤
        (logScale48:ℝ)*(Q:ℝ)*wedgePoissonRate (k:ℝ) ((P:ℝ)/(Q:ℝ)) := by
      by_cases h : 0≤(wedgeRateNumer48 P Q k).1
      · have hh : ((wedgeRateNumer48 P Q k).1.toNat:ℝ)=((wedgeRateNumer48 P Q k).1:ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg h
        rw [hh]
        exact hL
      · rw [Int.toNat_of_nonpos (le_of_not_ge h),Nat.cast_zero]
        positivity
    have hD := Nat.div_mul_le_self (A*(wedgeRateNumer48 P Q k).1.toNat) (B*Q)
    have hh := mul_le_mul_of_nonneg_left hNat (Nat.cast_nonneg (α:=ℝ) A)
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<(B:ℝ)*(Q:ℝ) by positivity)
    have ek : (logScale48:ℝ)*((A:ℝ)/(B:ℝ)) *
        wedgePoissonRate (k:ℝ) ((P:ℝ)/(Q:ℝ))*((B:ℝ)*(Q:ℝ)) =
        (A:ℝ)*((logScale48:ℝ)*(Q:ℝ)*wedgePoissonRate (k:ℝ) ((P:ℝ)/(Q:ℝ))) := by
      field_simp [hBr.ne']
    rw [ek]
    exact (by exact_mod_cast hD : (((A*(wedgeRateNumer48 P Q k).1.toNat/(B*Q):ℕ):ℝ))*
      ((B:ℝ)*(Q:ℝ))≤(A:ℝ)*((wedgeRateNumer48 P Q k).1.toNat:ℝ)).trans hh
  · rename_i hk
    have hk₀ : ¬(P:ℝ)/(Q:ℝ)≤k := by
      intro h
      exact hk (by exact_mod_cast (div_le_iff₀ hQr).1 h)
    simp only [if_neg hk₀,Nat.cast_zero,mul_zero,le_refl]

#print axioms wedgeRateNumer48_sound
#print axioms wedgeLo48_sound

theorem wedgeHi48_sound {P Q A B k : ℕ} (hP : 0<P) (hQ : 0<Q)
    (hB : 0<B) (hk : P≤k*Q) (hb : k*Q≤2^18*P) (hk₁ : k<768) :
    (logScale48:ℝ)*((A:ℝ)/(B:ℝ))*
        (wedgePoissonRate (k:ℝ) ((P:ℝ)/(Q:ℝ))+(k:ℝ)^2/(2*(1024-(k:ℝ))))≤
      (wedgeHi48 P Q A B k:ℝ) := by
  have hQr : (0:ℝ)<Q := by exact_mod_cast hQ
  have hBr : (0:ℝ)<B := by exact_mod_cast hB
  have hPr : (0:ℝ)<P := by exact_mod_cast hP
  have hk₀ : (P:ℝ)/(Q:ℝ)≤k := (div_le_iff₀ hQr).2 (by exact_mod_cast hk)
  have hU := (wedgeRateNumer48_sound hP hQ hk hb).2
  have hZ := wedge_poisson_nonneg (div_pos hPr hQr) hk₀
  have hZ' : (0:ℝ)≤(logScale48:ℝ)*(Q:ℝ)*wedgePoissonRate (k:ℝ) ((P:ℝ)/(Q:ℝ)) := by positivity
  have hW : 0≤(wedgeRateNumer48 P Q k).2 := by
    exact_mod_cast (show (0:ℝ)≤((wedgeRateNumer48 P Q k).2:ℝ) from hZ'.trans hU)
  have hC : (((wedgeRateNumer48 P Q k).2.toNat:ℕ):ℝ)=((wedgeRateNumer48 P Q k).2:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hW
  have hD₀ := le_ceilDiv_mul (A*(wedgeRateNumer48 P Q k).2.toNat) (B*Q) (Nat.mul_pos hB hQ)
  have hD₀r : (A:ℝ)*((wedgeRateNumer48 P Q k).2.toNat:ℝ)≤
      (ceilDiv (A*(wedgeRateNumer48 P Q k).2.toNat) (B*Q):ℝ)*((B:ℝ)*(Q:ℝ)) := by
    exact_mod_cast hD₀
  rw [hC] at hD₀r
  have h₀ : (logScale48:ℝ)*((A:ℝ)/(B:ℝ))*wedgePoissonRate (k:ℝ) ((P:ℝ)/(Q:ℝ))≤
      (ceilDiv (A*(wedgeRateNumer48 P Q k).2.toNat) (B*Q):ℝ) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<(B:ℝ)*(Q:ℝ) by positivity)
    have he : (logScale48:ℝ)*((A:ℝ)/(B:ℝ))*wedgePoissonRate (k:ℝ) ((P:ℝ)/(Q:ℝ))*
        ((B:ℝ)*(Q:ℝ)) =
        (A:ℝ)*((logScale48:ℝ)*(Q:ℝ)*wedgePoissonRate (k:ℝ) ((P:ℝ)/(Q:ℝ))) := by
      field_simp [hBr.ne']
    rw [he]
    exact (mul_le_mul_of_nonneg_left hU (by positivity)).trans hD₀r
  have hK : k<1024 := by omega
  have hKr : 0<(1024:ℝ)-(k:ℝ) := sub_pos.mpr (by exact_mod_cast hK)
  have hM : 0<B*(2*(1024-k)) := Nat.mul_pos hB (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hK))
  have hD₁ := le_ceilDiv_mul (A*k^2*logScale48) (B*(2*(1024-k))) hM
  have hD₁r : (A:ℝ)*(k:ℝ)^2*(logScale48:ℝ)≤
      (ceilDiv (A*k^2*logScale48) (B*(2*(1024-k))):ℝ)*((B:ℝ)*(2*(1024-(k:ℝ)))) := by
    have hh : ((A*k^2*logScale48:ℕ):ℝ)≤
        (ceilDiv (A*k^2*logScale48) (B*(2*(1024-k))):ℝ)*((B*(2*(1024-k)):ℕ):ℝ) := by
      exact_mod_cast hD₁
    push_cast [Nat.cast_sub hK.le] at hh
    exact hh
  have h₁ : (logScale48:ℝ)*((A:ℝ)/(B:ℝ))*((k:ℝ)^2/(2*(1024-(k:ℝ))))≤
      (ceilDiv (A*k^2*logScale48) (B*(2*(1024-k))):ℝ) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<(B:ℝ)*(2*(1024-(k:ℝ))) by positivity)
    have he : (logScale48:ℝ)*((A:ℝ)/(B:ℝ))*((k:ℝ)^2/(2*(1024-(k:ℝ))))*
        ((B:ℝ)*(2*(1024-(k:ℝ)))) = (A:ℝ)*(k:ℝ)^2*(logScale48:ℝ) := by
      field_simp [hBr.ne',hKr.ne']
      <;> ring
    rw [he]
    exact hD₁r
  unfold wedgeHi48
  push_cast
  linarith only [h₀,h₁]

#print axioms wedgeHi48_sound
end SharpKL
