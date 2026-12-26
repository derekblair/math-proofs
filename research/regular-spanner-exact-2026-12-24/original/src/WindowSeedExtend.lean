import WindowOneSeed
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
theorem window_seed_extend {d p q j:ℕ} (hd:1≤d) (hp:1≤p) (hq:1≤q)
 (h:GoodSeed (d+p-1) (2*d+p) (2*p+2*d-2+j)):
 GoodSeed (d+p-1) (q*(d+p)+d) (q*(d+p)+d-q+(p-1+j)) := by
  have hh:=goodSeed_extend (q-1) h
  have hk:d+p-1+1=d+p:=by omega
  rw [hk] at hh
  have hn:(q-1)*(d+p)+(2*d+p)=q*(d+p)+d:=by
    have hq':q=q-1+1:=by omega
    conv_rhs=>rw [hq',add_mul,one_mul]
    omega
  have he:(q-1)*(d+p-1)+(2*p+2*d-2+j)=q*(d+p)+d-q+(p-1+j):=by
    have hq':q=q-1+1:=by omega
    have hmul:q*(d+p)=q*(d+p-1)+q:=by
      conv_lhs=>rw [←hk,mul_add,mul_one]
    have hmul':q*(d+p-1)=(q-1)*(d+p-1)+(d+p-1):=by conv_lhs=>rw [hq',add_mul,one_mul]
    omega
  rw [hn,he] at hh
  exact hh
theorem window_one_seed_upper {k q:ℕ} (hk:5≤k) (hq:1≤q) (hpar:k%2=0):
 GoodSeed k (q*(k+1)+k) (q*(k+1)+k-q+HubEndpointCheck.sFor k 1) := by
  have hh:=window_one_seed k (by omega) hpar
  have h':GoodSeed (k+1-1) (2*k+1) (2*1+2*k-2+HubEndpointCheck.sFor k 1):=by
    rw [p_one_window_excess k hk hpar]
    convert hh using 1 <;> omega
  have he:=window_seed_extend (d:=k) (p:=1) (q:=q) (j:=HubEndpointCheck.sFor k 1) (by omega) (by decide) hq h'
  simpa using he
#print axioms window_seed_extend
#print axioms window_one_seed_upper
end ShapeReduction
