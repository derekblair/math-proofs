import OneChordCounterexample
import FkDisproof

/-! The boundary specialization in #171 and the graph in #185.
See RELEASE-PACKET.md for the two unmodified inputs and shared toolchain. -/

namespace BoundaryIso

open OneChordFamily

variable {k : ℕ}

/-- Keep the two hubs, then enumerate B, the remaining vertices of A,
and the two sets of private leaves in that order. -/
def index (hk : 3 ≤ k) : Vert k (2*k-2) → Fin (5*k-7)
  | .inl i => ⟨if i.val < 2 then i.val else k-1+i.val, by split <;> omega⟩
  | .inr (.inl j) => ⟨2+j.val, by omega⟩
  | .inr (.inr (false,p)) => ⟨3*k-3+p.val, by omega⟩
  | .inr (.inr (true,p)) => ⟨4*k-5+p.val, by omega⟩

private theorem bijective (hk : 3 ≤ k) : Function.Bijective (index hk) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y h
    rcases x with i | (j | ⟨_ | _, p⟩) <;>
      rcases y with a | (b | ⟨_ | _, q⟩) <;>
      simp [index, Fin.ext_iff] at h ⊢ <;> (try split_ifs at h) <;> omega
  · simp [Vert, Fintype.card_sum, Fintype.card_prod]
    omega

set_option maxHeartbeats 2000000 in
private theorem adjacency (hk : 3 ≤ k) (x y : Vert k (2*k-2)) :
    (STRC6.Fk k).Adj (index hk x) (index hk y) ↔
      (graph k (2*k-2) (by omega)).Adj x y := by
  change STRC6.fkAdjBool k _ _ = true ↔ OneChordFamily.Rel _ x y
  rcases x with i | (j | ⟨_ | _, p⟩) <;>
    rcases y with a | (b | ⟨_ | _, q⟩) <;>
    simp [OneChordFamily.Rel, hub, index, STRC6.fkAdjBool,
      STRC6.fkAdjOrd, Fin.ext_iff, ite_eq_iff] <;>
    (try split_ifs) <;> (try omega)
  all_goals
    have leafBound (p : Fin (2*k-2-k)) : 3*k-3+p.val < 4*k-5 := by omega
    simp_all
    omega

/-- The two presentations define isomorphic graphs at every boundary cap. -/
noncomputable def iso (hk : 3 ≤ k) :
    graph k (2*k-2) (by omega) ≃g STRC6.Fk k :=
  ⟨Equiv.ofBijective (index hk) (bijective hk), fun {x y} => adjacency hk x y⟩

#print axioms BoundaryIso.iso

end BoundaryIso
