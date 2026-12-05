import FastWordRows
import WordXorSpec

namespace TripodClosurePure
open TripodTerminal

theorem fast_mapped_exact (audit : lowXorAudit=true) (pop : lowCountAudit=true)
    (a b : Flux) (z : Nat) (hz : z<256) :
    (fastFork (mapReference a left) (mapReference b right)).contains z=true ↔
      ∃ i<256, ∃ j<256, a.contains i=true ∧ b.contains j=true ∧
        (z=left i^^^right j ∨ z=tau (left i^^^right j)) := by
  rw [fast_fork_eq audit pop]
  unfold referenceFork
  rw [contains_orFlux,Bool.or_eq_true,exactTau_x audit _ z hz,
      conv_xor audit _ _ z hz,conv_xor audit _ _ _ (bound_tau z hz)]
  constructor
  · intro h
    rcases h with ⟨x,hx,y,hy,ax,by₀,e⟩|⟨x,hx,y,hy,ax,by₀,e⟩
    · obtain ⟨i,hi,ai,rfl⟩ := (mapReference_exact a left bound_left x hx).mp ax
      obtain ⟨j,hj,bj,rfl⟩ := (mapReference_exact b right bound_right y hy).mp by₀
      exact ⟨i,hi,j,hj,ai,bj,Or.inl e⟩
    · obtain ⟨i,hi,ai,rfl⟩ := (mapReference_exact a left bound_left x hx).mp ax
      obtain ⟨j,hj,bj,rfl⟩ := (mapReference_exact b right bound_right y hy).mp by₀
      exact ⟨i,hi,j,hj,ai,bj,Or.inr ((tau_invol z hz).symm.trans (congrArg tau e))⟩
  · rintro ⟨i,hi,j,hj,ai,bj,e⟩
    have lix := bound_left i hi
    have rjx := bound_right j hj
    have ax := (mapReference_exact a left bound_left (left i) lix).mpr ⟨i,hi,ai,rfl⟩
    have bx := (mapReference_exact b right bound_right (right j) rjx).mpr ⟨j,hj,bj,rfl⟩
    rcases e with e|e
    · exact Or.inl ⟨left i,lix,right j,rjx,ax,bx,e⟩
    · refine Or.inr ⟨left i,lix,right j,rjx,ax,bx,?_⟩
      rw [e,tau_invol _ (Nat.xor_lt_two_pow (n:=8) lix rjx)]

#print axioms fast_mapped_exact
end TripodClosurePure
