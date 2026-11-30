import Mathlib

namespace OrbitMatching

variable {V : Type*}

def pairGraph (a b : Equiv.Perm V) : SimpleGraph (V ⊕ V) where
  Adj
    | .inl i, .inr j => a i = j ∨ b i = j
    | .inr j, .inl i => a i = j ∨ b i = j
    | _, _ => False
  symm := by constructor; intro u v; cases u <;> cases v <;> exact id
  loopless := by constructor; intro u; cases u <;> exact id

def project (b : Equiv.Perm V) : V ⊕ V → V
  | .inl i => i
  | .inr j => b.symm j

theorem step_forward (a b : Equiv.Perm V) (i : V) :
    (pairGraph a b).Reachable (.inl i) (.inl ((b⁻¹ * a) i)) := by
  apply SimpleGraph.Reachable.trans (v := .inr (a i))
  · apply SimpleGraph.Adj.reachable
    exact Or.inl rfl
  · apply SimpleGraph.Adj.reachable
    exact Or.inr (b.apply_symm_apply (a i))

theorem sameCycle_of_reachable (a b : Equiv.Perm V) {u v : V ⊕ V}
    (h : (pairGraph a b).Reachable u v) :
    (b⁻¹ * a).SameCycle (project b u) (project b v) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Equiv.Perm.SameCycle.refl _ _
  | @tail x y _ hxy ih =>
    apply ih.trans
    cases x with
    | inl i =>
      cases y with
      | inl j => contradiction
      | inr j =>
        rcases hxy with h | h
        · subst j
          exact (Equiv.Perm.SameCycle.refl (b⁻¹ * a) i).apply_right
        · subst j
          simpa [project] using Equiv.Perm.SameCycle.refl (b⁻¹ * a) i
    | inr j =>
      cases y with
      | inr k => contradiction
      | inl i =>
        rcases hxy with h | h
        · subst j
          exact (Equiv.Perm.SameCycle.refl (b⁻¹ * a) i).apply_left
        · subst j
          simpa [project] using Equiv.Perm.SameCycle.refl (b⁻¹ * a) i

theorem reachable_of_sameCycle [Finite V] (a b : Equiv.Perm V) {i j : V}
    (h : (b⁻¹ * a).SameCycle i j) :
    (pairGraph a b).Reachable (.inl i) (.inl j) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (step_forward a b _)

theorem reachable_iff_sameCycle [Finite V] (a b : Equiv.Perm V) (u v : V ⊕ V) :
    (pairGraph a b).Reachable u v ↔ (b⁻¹ * a).SameCycle (project b u) (project b v) := by
  constructor
  · exact sameCycle_of_reachable a b
  · intro h
    have left_link (z : V ⊕ V) : (pairGraph a b).Reachable (.inl (project b z)) z := by
      cases z with
      | inl i => exact SimpleGraph.Reachable.refl _
      | inr j =>
        apply SimpleGraph.Adj.reachable
        exact Or.inr (b.apply_symm_apply j)
    exact (left_link u).symm.trans ((reachable_of_sameCycle a b h).trans (left_link v))

theorem preconnected_iff [Finite V] (a b : Equiv.Perm V) :
    (pairGraph a b).Preconnected ↔ ∀ i j, (b⁻¹ * a).SameCycle i j := by
  constructor
  · intro h i j
    exact (reachable_iff_sameCycle a b (.inl i) (.inl j)).mp (h _ _)
  · intro h u v
    exact (reachable_iff_sameCycle a b u v).mpr (h _ _)

def orbitPerm (a : Equiv.Perm V) (x : V) : Equiv.Perm {i // a.SameCycle x i} :=
  a.subtypePerm (fun _ => Equiv.Perm.sameCycle_apply_right)

theorem orbit_pair_connected [Finite V] (a : Equiv.Perm V) (x : V) :
    (pairGraph (orbitPerm a x) 1).Connected := by
  let i : {i // a.SameCycle x i} := ⟨x, Equiv.Perm.SameCycle.refl _ _⟩
  have h : (pairGraph (orbitPerm a x) 1).Preconnected := by
    apply (preconnected_iff _ _).mpr
    intro u v
    simpa [orbitPerm] using u.property.symm.trans v.property
  let : Nonempty ({i // a.SameCycle x i} ⊕ {i // a.SameCycle x i}) := ⟨.inl i⟩
  exact ⟨h⟩

#print axioms step_forward
#print axioms reachable_iff_sameCycle
#print axioms preconnected_iff
#print axioms orbit_pair_connected

end OrbitMatching
