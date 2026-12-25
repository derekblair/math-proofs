import ShapeAHubFrame
open Finset Classical GraphClassRows WindowStructure HubEndpointCheck
namespace ShapeANoHub
theorem frame_cheap_forces_strip {d p N:ℕ} (_hp:1≤p) (hpd:p≤d)
    (hcheap:N≤sFor d p)
    (hsq:2*p*(d+1-p)≤N*N) (hlin:d+1-p+1-(d+1-p)/(2*p)≤N) :
    let j:=d+1-p
    let r:=j-2*p
    3≤p ∧ p≤r ∧ r≤2*p-3 ∧ j=2*p+r ∧ N+1≤j+strip p j := by
  let j:=d+1-p
  let r:=j-2*p
  have hc:cr (2*p*j)≤N:=(cr_le_iff _ _).mpr hsq
  have hm:max (cr (2*p*j)) (j+1-j/(2*p))≤N:=max_le hc hlin
  have heq:sFor d p=max (cr (2*p*j)) (j+1-j/(2*p))+strip p j-1:=rfl
  rw [heq] at hcheap
  have hjpos:1≤j:=by dsimp [j]; omega
  have hlinpos:1≤j+1-j/(2*p):=by have h:=Nat.div_le_self j (2*p); omega
  have hpos:0<strip p j:=by
    by_contra! h
    have h0:strip p j=0:=by omega
    rw [h0,add_zero] at hcheap
    have hmpos:1≤max (cr (2*p*j)) (j+1-j/(2*p)):=le_trans hlinpos (le_max_right _ _)
    omega
  obtain ⟨hp3,hj3,hj4,hq⟩:=strip_pos_spec hpos
  have hcr:cr (2*p*j)≤j:=by
    apply (cr_le_iff _ _).mpr
    exact Nat.mul_le_mul_right j (by omega)
  have hmax:max (cr (2*p*j)) (j+1-j/(2*p))=j:=by rw [hq]; simp [max_eq_right hcr]
  rw [hmax] at hcheap
  have hr1:p≤r:=by dsimp [r]; omega
  have hr2:r≤2*p-3:=by dsimp [r]; omega
  have hr3:j=2*p+r:=by dsimp [r]; omega
  change 3≤p ∧ p≤r ∧ r≤2*p-3 ∧ j=2*p+r ∧ N+1≤j+strip p j
  exact ⟨hp3,hr1,hr2,hr3,by omega⟩
#print axioms frame_cheap_forces_strip
end ShapeANoHub
