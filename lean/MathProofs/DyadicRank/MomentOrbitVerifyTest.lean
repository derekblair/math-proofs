import MathProofs.DyadicRank.MomentOrbitVerifyCycle

/-! An identity fallback can be constant only on a singleton.
There every permutation already preserves the graph and weights. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route Sieve.Pinned Finset
variable {n p : ℕ}

theorem oneGate_iff (α M : ℕ) (N : Input n) (w : Rows n p) (e : Equiv.Perm (Fin n)) (x : Fin n) :
    (oneGate α M N w e x).1 = true ↔ Preserves N w e ∧ OneCycle e := by
  rw [oneGate_keys]
  constructor
  · intro hk
    have hs : orbitTest (Discovery.prepare N).1 N w e = true := by
      by_contra h
      have he (y : Fin n) : e y = y := by
        have ha := (hk (e y)).trans (hk y).symm
        simp only [orbitKey,ite_eq_right h] at ha
        exact ha
      apply h
      apply (orbitTest_iff N w e).mpr
      exact ⟨fun a b => by rw [he a,he b],fun j a => by rw [he a]⟩
    refine ⟨(orbitTest_iff N w e).mp hs,?_⟩
    intro a b
    have ha := (hk a).trans (hk b).symm
    simp only [orbitKey,ite_eq_left hs] at ha
    exact reaches_of_least e.injective ha
  · rintro ⟨he,hc⟩ y
    have ht := (orbitTest_iff N w e).mpr he
    have hm (a : Fin n) : leastImage e a ∈ fixedSites (leastImage e) :=
      mem_filter.mpr ⟨mem_univ _,leastImage_fixed e a⟩
    simp only [orbitKey,ite_eq_left ht]
    exact card_le_one.mp (fixedSites_one (f := e) hc) _ (hm y) _ (hm x)

end DyadicRank.Cache.Slots.Deferred.Direct
