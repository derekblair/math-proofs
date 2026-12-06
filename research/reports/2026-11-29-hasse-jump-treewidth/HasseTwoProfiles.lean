import Mathlib

namespace HasseTwoProfiles

variable {V : Type*} [PartialOrder V]

/-- A three-cover chain cannot have an undirected cover between its extremities. -/
theorem noShortcut {a b c d : V} (ab : a ⋖ b) (bc : b ⋖ c) (cd : c ⋖ d) :
    ¬ (a ⋖ d ∨ d ⋖ a) := by
  rintro (ad | da)
  · exact ad.2 ab.lt (bc.lt.trans cd.lt)
  · exact (not_lt_of_ge (ab.lt.trans (bc.lt.trans cd.lt)).le) da.lt

variable {S N : Set V}

def outward (N : Set V) (a : V) : Set V := {v | v ∈ N ∧ a ⋖ v}

theorem subset_of_nonempty
    (cross : ∀ u ∈ S, ∀ v ∈ N, u ⋖ v ∨ v ⋖ u)
    {a b : V} (aS : a ∈ S) (bS : b ∈ S) (nb : (outward N b).Nonempty) :
    outward N a ⊆ outward N b := by
  rintro x ⟨xN, ax⟩
  refine ⟨xN, ?_⟩
  by_contra hbx
  have xb := (cross b bS x xN).resolve_left hbx
  obtain ⟨y, yN, by'⟩ := nb
  exact noShortcut ax xb by' (cross a aS y yN)

theorem eq_of_nonempty
    (cross : ∀ u ∈ S, ∀ v ∈ N, u ⋖ v ∨ v ⋖ u)
    {a b : V} (aS : a ∈ S) (bS : b ∈ S)
    (na : (outward N a).Nonempty) (nb : (outward N b).Nonempty) :
    outward N a = outward N b :=
  Set.Subset.antisymm (subset_of_nonempty cross aS bS nb)
    (subset_of_nonempty cross bS aS na)

theorem full_if_some_empty
    (cross : ∀ u ∈ S, ∀ v ∈ N, u ⋖ v ∨ v ⋖ u)
    {a b : V} (aS : a ∈ S) (bS : b ∈ S)
    (na : (outward N a).Nonempty) (hb : outward N b = ∅) :
    outward N a = N := by
  apply Set.Subset.antisymm
  · exact fun _ h => h.1
  · intro x xN
    refine ⟨xN, ?_⟩
    by_contra hax
    have xa := (cross a aS x xN).resolve_left hax
    obtain ⟨y, yN, ay⟩ := na
    have hby : ¬ b ⋖ y := by
      intro he
      have hm : y ∈ outward N b := ⟨yN, he⟩
      rw [hb] at hm
      exact hm
    have yb := (cross b bS y yN).resolve_left hby
    exact noShortcut xa ay yb (Or.symm (cross b bS x xN))

/-- Under complete cross adjacency, the outgoing rows use at most two sets. -/
theorem twoProfiles
    (cross : ∀ u ∈ S, ∀ v ∈ N, u ⋖ v ∨ v ⋖ u) :
    ∃ R : Set V, ∀ a ∈ S, outward N a = ∅ ∨ outward N a = R := by
  classical
  by_cases h : ∃ b ∈ S, (outward N b).Nonempty
  · obtain ⟨b, bS, nb⟩ := h
    refine ⟨outward N b, ?_⟩
    intro a aS
    by_cases na : (outward N a).Nonempty
    · exact Or.inr (eq_of_nonempty cross aS bS na nb)
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp na)
  · refine ⟨∅, ?_⟩
    intro a aS
    exact Or.inl (Set.not_nonempty_iff_eq_empty.mp (fun na => h ⟨a, aS, na⟩))

end HasseTwoProfiles

#print axioms HasseTwoProfiles.noShortcut
#print axioms HasseTwoProfiles.full_if_some_empty
#print axioms HasseTwoProfiles.twoProfiles

namespace HasseTwoProfiles

/-- Opposite crossing comparisons rule out two prescribed consecutive pairs. -/
theorem adjacencyPorts {V : Type*} (p : V → ℕ) (inj : Function.Injective p)
    {a b x y : V} (adj₁ : p x = p a + 1) (adj₂ : p y = p b + 1)
    (cross₁ : p a < p y) (cross₂ : p b < p x) :
    a = b ∧ x = y := by
  have hab : p a = p b := by omega
  have hxy : p x = p y := by omega
  exact ⟨inj hab, inj hxy⟩

end HasseTwoProfiles

#print axioms HasseTwoProfiles.adjacencyPorts
