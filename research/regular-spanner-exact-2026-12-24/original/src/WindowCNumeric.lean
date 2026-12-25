import WindowStarMatching
import AllHubNo
open Finset Classical HubEndpointCheck
namespace ShapeReduction
set_option maxHeartbeats 3000000 in
theorem window_caseC_numbers (d p:ℕ) (hp:2≤p) (hj:1≤d+1-p) (hj2:d+1-p≤2*p)
 (hpar:(p*(d+1-p))%2=0):
 let M:=cr (2*p*(d+1-p))
 let r:=M/2
 let s:=(M+1)/2
 let l:=(2*r*s-p*(d+1-p))/2
 1≤r ∧ 1≤s ∧ r≤p ∧ s≤p ∧ r≤d-1 ∧ s≤d-1 ∧
 r+s=M ∧ 2*l≤r+s-1 ∧ 2*r*s=p*(d+1-p)+2*l := by
  dsimp only
  let j:=d+1-p
  let M:=cr (2*p*j)
  let r:=M/2
  let s:=(M+1)/2
  let l:=(2*r*s-p*j)/2
  change 1≤r ∧ 1≤s ∧ r≤p ∧ s≤p ∧ r≤d-1 ∧ s≤d-1 ∧ r+s=M ∧ 2*l≤r+s-1 ∧ 2*r*s=p*j+2*l
  have hM2:2≤M:=by
    by_contra! h
    have hh: M≤1:=by omega
    have hh':2*p*j≤1*1 := (cr_le_iff _ _).mp hh
    nlinarith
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
  have hd':d=p+j-1:=by dsimp [j]; omega
  have hsd:s≤d-1:=by
    by_cases he:j=1
    · have hd0:d=p:=by omega
      have hMsmall:M≤2*(p-1) := (cr_le_iff _ _).mpr (by
        rw [he,mul_one]
        have hh:2≤2*(p-1):=by omega
        have hh2: p≤2*(p-1):=by omega
        exact Nat.mul_le_mul hh hh2)
      dsimp [s]
      omega
    · omega
  have hrd:r≤d-1:=by
    have hh:r≤s:=by dsimp [r,s]; omega
    omega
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
  have hbalmod:(2*r*s-p*j)%2=0:=by
    have hpar':(p*j)%2=0:=hpar
    have he:(2*r*s)%2=0:=by rw [Nat.mul_assoc]; simp
    omega
  have hle:2*r*s-p*j≤r+s-1:=by
    by_cases he:M%2=0
    · have hm:M=2*r:=by dsimp [r]; omega
      have hsr:s=r:=by omega
      have hMprev:M-1=2*r-1:=by omega
      have hprev:(M-1)+1=2*r:=by omega
      have hmul:(M-1)*(M-1)+4*r=4*r*r+1:=by nlinarith only [hprev]
      have hbound:2*r*s≤p*j+(r+s-1):=by
        rw [hsr]
        have h1:2*(2*r*r)+1<2*(p*j)+4*r:=by nlinarith only [hmul,hMmin]
        omega
      omega
    · have hm:M=2*r+1:=by dsimp [r]; omega
      have hsr:s=r+1:=by omega
      have hprev:M-1=2*r:=by omega
      rw [hprev] at hMmin
      have hbound:2*r*s≤p*j+(r+s-1):=by
        rw [hsr]
        have h1:2*(2*r*r)<2*(p*j):=by nlinarith only [hMmin]
        have h2:2*r*r<p*j:=by omega
        rw [show 2*r*(r+1)=2*r*r+2*r from by ring]
        omega
      omega
  refine ⟨hr,hs,hrp,hsp,hrd,hsd,hrs,?_,?_⟩ <;> dsimp [l] <;> omega
#print axioms window_caseC_numbers
end ShapeReduction
