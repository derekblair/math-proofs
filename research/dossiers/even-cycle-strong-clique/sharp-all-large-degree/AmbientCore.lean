import WeightedLift

namespace StrongCliqueWeighted

variable {V U W : Type*}

/-- Pull any disjoint core/exterior injections back to the typed lift model.
The conclusion is ambient adjacency, and the excluded cycle is a Mathlib
simple cycle of the original graph. -/
theorem ambient_complete_core_of_no_cycle [Fintype V] (G : SimpleGraph W)
    (v : V → W) (u : U → W) (hinj : Function.Injective (Sum.elim v u))
    (k : ℕ) (hk : 3 ≤ k) (hc : Fintype.card V = 2*k-1)
    (hcommon : ∀ a b, a ≠ b → ¬G.Adj (v a) (v b) →
      ∃ s : Finset U, k ≤ s.card ∧
        ∀ x ∈ s, G.Adj (v a) (u x) ∧ G.Adj (u x) (v b))
    (hno : ¬ ∃ x : W, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k) :
    ∀ a b, a ≠ b → G.Adj (v a) (v b) := by
  classical
  let H := G.comap (Sum.elim v u)
  let f : H →g G := SimpleGraph.Hom.comap (Sum.elim v u) G
  let w := fun a b : V ↦ if G.Adj (v a) (v b) then 1 else 2
  have hsym : ∀ a b, w a b = w b a := by
    intro a b
    have he : G.Adj (v a) (v b) ↔ G.Adj (v b) (v a) := ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    simp [w, he]
  have hw : ∀ a b, w a b = 1 ∨ w a b = 2 := by
    intro a b
    by_cases he : G.Adj (v a) (v b) <;> simp [w, he]
  have h₁ : ∀ a b, a ≠ b → w a b = 1 → H.Adj (Sum.inl a) (Sum.inl b) := by
    intro a b _ hh
    change G.Adj (v a) (v b)
    by_contra hneg
    simp [w, hneg] at hh
  have h₂ : SpareExterior H w k := by
    apply spareExterior_of_finset
    intro a b he hh
    have ha : ¬G.Adj (v a) (v b) := by
      intro hadj
      simp [w, hadj] at hh
    exact hcommon a b he ha
  have hNoH : ¬ ∃ x : V ⊕ U, ∃ p : H.Walk x x, p.IsCycle ∧ p.length = 2*k := by
    rintro ⟨x,p,hp,hL⟩
    have hf : Function.Injective f := hinj
    exact hno ⟨f x, p.map f,
      (SimpleGraph.Walk.isCycle_map_iff_of_injective hf).2 hp, by simpa using hL⟩
  exact complete_core_of_no_cycle H w k hk hc hsym hw h₁ h₂ hNoH

/-- The final incidence-and-deficit arithmetic, in doubled edge counts. -/
theorem linear_cutoff_arithmetic (n q Δ total core : ℤ)
    (hq : q ≤ n) (hd : 9*(n-1) ≤ 2*Δ)
    (hincidence : 2*total+2*core ≤ 2*q*Δ+2*(n-q)*(3*n-3))
    (hdeficit : n*(n-1)-2*core ≤ 3*(n-q)*(n-1)) :
    2*total + n*(n-1) ≤ 2*n*Δ := by
  have h := mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hd)
  nlinarith only [h, hincidence, hdeficit]

#print axioms ambient_complete_core_of_no_cycle
#print axioms linear_cutoff_arithmetic

end StrongCliqueWeighted
