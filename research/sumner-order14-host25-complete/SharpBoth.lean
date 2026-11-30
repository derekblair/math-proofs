import Sumner14Sharp

namespace Sumner14Sharp

def rev (u : Fin 25) : Fin 25 :=
  ⟨24 - u.val, by omega⟩

theorem rev_injective : Function.Injective rev := by
  intro u v h
  apply Fin.ext
  have e := congrArg Fin.val h
  change 24 - u.val = 24 - v.val at e
  have hu := u.isLt
  have hv := v.isLt
  omega

theorem arc_reverse (u v : Fin 25) : arc (rev u) (rev v) ↔ arc v u := by
  have hu := u.isLt
  have hv := v.isLt
  unfold arc rev
  simp only
  omega

/-- The same cyclic tournament also excludes the inward star. -/
theorem no_in_star (u : Fin 25) (f : Fin 13 → Fin 25) (inj : Function.Injective f) :
    ¬∀ i, arc (f i) u := by
  intro h
  apply no_out_star (rev u) (rev ∘ f) (rev_injective.comp inj)
  intro i
  exact (arc_reverse u (f i)).2 (h i)

/-- Bookkeeping identities for the replayed disjoint cohorts,
not a Lean proof of the enumerators or their reported counts. -/
theorem recorded_count_identities :
    (2173552 + 147132 + 19 + 3 : Nat) = 2320706 ∧
    (1775626 + 2320706 + 934541 + 269381 : Nat) = 5300254 ∧
    (5300254 + 1 : Nat) = 5300255 := by decide

#print axioms no_in_star
#print axioms recorded_count_identities

end Sumner14Sharp
