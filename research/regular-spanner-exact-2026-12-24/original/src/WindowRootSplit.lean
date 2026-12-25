import WindowESeed
open HubEndpointCheck
namespace ShapeReduction
set_option maxHeartbeats 3000000 in
theorem root_split_bounds (p j:ℕ) (hp:3≤p) (hj:1≤j) (hj2:j≤2*p):
 let M:=cr (2*p*j)
 let r:=M/2
 let s:=(M+1)/2
 1≤r ∧ 2≤s ∧ r≤p ∧ s≤p ∧ r+s=M ∧ p*j≤2*r*s ∧ 2*r*s-p*j<2*r:=by
  dsimp only
  let M:=cr (2*p*j)
  let r:=M/2
  let s:=(M+1)/2
  change 1≤r ∧ 2≤s ∧ r≤p ∧ s≤p ∧ r+s=M ∧ p*j≤2*r*s ∧ 2*r*s-p*j<2*r
  have hM2:3≤M:=by
    by_contra! h
    have hh: M≤2:=by omega
    have hh':2*p*j≤2*2 := (cr_le_iff _ _).mp hh
    nlinarith [Nat.mul_le_mul (show 3≤p by omega) hj]
  have hMupper:M≤2*p:= (cr_le_iff _ _).mpr (by nlinarith [Nat.mul_le_mul_left (2*p) hj2])
  have hMlower:2*p*j≤M*M := (cr_le_iff _ _).mp (le_refl M)
  have hMmin:(M-1)*(M-1)<2*p*j:=by
    by_contra! hh
    have :=(cr_le_iff _ _).mpr hh
    omega
  have hrs:r+s=M:=by dsimp [r,s]; omega
  have hr:1≤r:=by dsimp [r]; omega
  have hs:1≤s:=by dsimp [s]; omega
  have hrp:r≤p:=by dsimp [r]; omega
  have hsp:s≤p:=by dsimp [s]; omega
  have hbalance: p*j≤2*r*s:=by
    by_cases he:M%2=0
    · have hm:M=2*r:=by dsimp [r]; omega
      have hsr:s=r:=by omega
      rw [hm] at hMlower
      rw [hsr]
      nlinarith
    · have hm:M=2*r+1:=by dsimp [r]; omega
      have hsr:s=r+1:=by omega
      rw [hm] at hMlower
      rw [hsr]
      have hh:2*p*j≤4*r*r+4*r+1:=by nlinarith only [hMlower]
      have hh':p*j≤2*r*r+2*r:=by
        have h1:2*(p*j)≤2*(2*r*r+2*r)+1:=by nlinarith only [hh]
        omega
      nlinarith only [hh']
  have hle:2*r*s-p*j≤2*r-1:=by
    by_cases he:M%2=0
    · have hm:M=2*r:=by dsimp [r]; omega
      have hsr:s=r:=by omega
      have hMprev:M-1=2*r-1:=by omega
      have hprev:(M-1)+1=2*r:=by omega
      have hmul:(M-1)*(M-1)+4*r=4*r*r+1:=by nlinarith only [hprev]
      have hbound:2*r*s≤p*j+(2*r-1):=by
        rw [hsr]
        have h1:2*(2*r*r)+1<2*(p*j)+4*r:=by nlinarith only [hmul,hMmin]
        omega
      omega
    · have hm:M=2*r+1:=by dsimp [r]; omega
      have hsr:s=r+1:=by omega
      have hprev:M-1=2*r:=by omega
      rw [hprev] at hMmin
      have hbound:2*r*s≤p*j+(2*r-1):=by
        rw [hsr]
        have h1:2*(2*r*r)<2*(p*j):=by nlinarith only [hMmin]
        have h2:2*r*r<p*j:=by omega
        rw [show 2*r*(r+1)=2*r*r+2*r from by ring]
        omega
      omega
  exact ⟨hr,by dsimp [s]; omega,hrp,hsp,hrs,hbalance,by omega⟩
#print axioms root_split_bounds
end ShapeReduction
