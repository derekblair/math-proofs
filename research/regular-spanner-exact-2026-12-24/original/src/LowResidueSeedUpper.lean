import LowSeedExact
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
theorem low_residue_seed_upper {k r q:ℕ} (hq:1≤q) (hr:2≤r) (hlo:2*r≤k)
 (hpar:((q*(k+1)+r)*k)%2=0) :
 GoodSeed k (q*(k+1)+r) (q*(k+1)+r-q+(k-r)) := by
  let m:=k+1-r
  have hkm:k+1=r+m:=by dsimp [m]; omega
  have hm:r<m:=by omega
  have hpar':(m*r)%2=0:=by rw [mul_comm]; exact seed_regular_excess_parity (n:=q*(k+1)+r) rfl hkm hpar
  have hs:=lowSeed_exact r m (by omega) hm hpar'
  have hK:r+m-1=k:=by omega
  rw [hK] at hs
  have hext:=goodSeed_extend (q-1) hs
  have hmul:(q-1)*(k+1)+(2*r+m)=q*(k+1)+r:=by
    have hq':q=q-1+1:=by omega
    conv_rhs => rw [hq',add_mul,one_mul]
    omega
  have he:(q-1)*k+(2*m+2*r-2)=q*(k+1)+r-q+(k-r):=by
    have hqk:q*(k+1)=q*k+q:=by rw [mul_add,mul_one]
    have hq':q=q-1+1:=by omega
    have hqk':q*k=(q-1)*k+k:=by conv_lhs=>rw [hq',add_mul,one_mul]
    omega
  rw [hmul,he] at hext
  exact hext
#print axioms low_residue_seed_upper
end ShapeReduction
