import MathProofs.FiveCycleRamsey.Final
import Mathlib.Analysis.Real.Sqrt

namespace C5Radius

/-- Sharpness witness for `c5free_finite_sharp_six`: `K₄` is `C₅`-free with
`α(K₄) = 1` and `e(K₄) = 6 = 6 · 1²`. -/
theorem sharp_six_tight_K4 :
    let G : SimpleGraph (Fin 4) := ⊤
    (∀ (v : Fin 4) (p : G.Walk v v), p.length = 5 → ¬ p.IsCycle) ∧
    G.indepNum = 1 ∧
    Nat.card G.edgeSet = 6 ∧
    Nat.card G.edgeSet = 6 * G.indepNum ^ 2 := by
  classical
  let G : SimpleGraph (Fin 4) := ⊤
  have hnoC5 : ∀ (v : Fin 4) (p : G.Walk v v), p.length = 5 → ¬ p.IsCycle := by
    intro v p hlen hcyc
    have hnd : p.support.tail.Nodup := hcyc.support_nodup
    have hcard : p.support.tail.length ≤ Fintype.card (Fin 4) := by
      have hsub : p.support.tail.toFinset.card ≤ Fintype.card (Fin 4) := Finset.card_le_univ _
      rwa [List.toFinset_card_of_nodup hnd] at hsub
    have htail : p.support.tail.length = 5 := by
      rw [List.length_tail, SimpleGraph.Walk.length_support, hlen]
    have h4 : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
    omega
  have hindep : G.indepNum = 1 := by
    apply le_antisymm
    · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
      rw [← hs.card_eq]
      by_contra h
      have hgt : 1 < s.card := Nat.lt_of_not_ge h
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
      exact hs.isIndepSet ha hb hab hab
    · have h1 : G.IsIndepSet ({(0 : Fin 4)} : Finset (Fin 4)) := by
        intro x hx y hy hne
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
        exact (hne (hx.trans hy.symm)).elim
      simpa using h1.card_le_indepNum
  have hedges : Nat.card G.edgeSet = 6 := by
    rw [Nat.card_eq_fintype_card]
    have h2 : 2 * G.edgeFinset.card = ∑ v : Fin 4, G.degree v :=
      G.sum_degrees_eq_twice_card_edges.symm
    have hdeg : ∀ v : Fin 4, G.degree v = 3 := by
      intro v
      have htop : G.neighborFinset v = Finset.univ.erase v := by
        ext x
        simp [G, ne_comm]
      rw [← G.card_neighborFinset_eq_degree, htop, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin]
    have hsum : (∑ v : Fin 4, G.degree v) = 12 := by
      simp [hdeg]
    have hfin : G.edgeFinset.card = 6 := by omega
    simpa [SimpleGraph.edgeFinset] using hfin
  refine ⟨hnoC5, hindep, hedges, ?_⟩
  rw [hindep, hedges]
  norm_num

end C5Radius

namespace FiveCycleBound

/-- `ForcesFiveCycle K N` holds if every symmetric `K`-edge-coloring of `K_N`
contains a monochromatic `5`-cycle. -/
def ForcesFiveCycle (K N : ℕ) : Prop :=
  ∀ (c : Fin N → Fin N → Fin K) (sym : ∀ x y, c x y = c y x),
    ∃ (i : Fin K) (v : Fin N) (p : (colorGraph c sym i).Walk v v),
      p.length = 5 ∧ p.IsCycle

theorem exists_forcesFiveCycle (k : ℕ) : ∃ N, ForcesFiveCycle (k + 1) N := by
  set B := 25 * 54 ^ k * (k + 1).factorial
  refine ⟨B + 1, ?_⟩
  intro c sym
  by_contra h
  push Not at h
  have hub := multicolor_five_cycle_upper k c sym (fun i v p hp => h i v p hp)
  rw [Fintype.card_fin] at hub
  have hub' : 5 ^ k * (B + 2) ^ 2 ≤ B := hub
  have h5 : 1 ≤ 5 ^ k := Nat.one_le_pow k 5 (by decide)
  have hsq : (B + 2) ^ 2 ≤ 5 ^ k * (B + 2) ^ 2 := by
    simpa only [one_mul] using Nat.mul_le_mul_right ((B + 2) ^ 2) h5
  have hgt : B < (B + 2) ^ 2 := by nlinarith
  omega

section RamseyNum
open Classical

/-- The multicolor `5`-cycle Ramsey number `R_{k+1}(C_5)`, defined as the least
order `N` forcing a monochromatic `5`-cycle in every symmetric `(k + 1)`-coloring
of `K_N`. -/
noncomputable def fiveCycleRamseyNum (k : ℕ) : ℕ :=
  Nat.find (exists_forcesFiveCycle k)

theorem fiveCycleRamseyNum_forces (k : ℕ) :
    ForcesFiveCycle (k + 1) (fiveCycleRamseyNum k) :=
  Nat.find_spec (exists_forcesFiveCycle k)

theorem fiveCycleRamseyNum_min (k m : ℕ) (hm : m < fiveCycleRamseyNum k) :
    ¬ ForcesFiveCycle (k + 1) m :=
  Nat.find_min (exists_forcesFiveCycle k) hm

end RamseyNum

theorem fiveCycleRamseyNum_ge_five (k : ℕ) : 5 ≤ fiveCycleRamseyNum k := by
  by_contra h
  have hlt : fiveCycleRamseyNum k ≤ 4 := by omega
  have hforce := fiveCycleRamseyNum_forces k
  let c : Fin (fiveCycleRamseyNum k) → Fin (fiveCycleRamseyNum k) → Fin (k + 1) :=
    fun _ _ => 0
  have hsym : ∀ x y, c x y = c y x := fun _ _ => rfl
  obtain ⟨i, v, p, hlen, hcyc⟩ := hforce c hsym
  have hnd : p.support.tail.Nodup := hcyc.support_nodup
  have hcard : p.support.tail.length ≤ Fintype.card (Fin (fiveCycleRamseyNum k)) := by
    have hsub : p.support.tail.toFinset.card ≤ Fintype.card (Fin (fiveCycleRamseyNum k)) :=
      Finset.card_le_univ _
    rwa [List.toFinset_card_of_nodup hnd] at hsub
  have htail : p.support.tail.length = 5 := by
    rw [List.length_tail, SimpleGraph.Walk.length_support, hlen]
  rw [Fintype.card_fin] at hcard
  omega

theorem fiveCycleRamseyNum_upper_nat (k : ℕ) :
    5 ^ k * (fiveCycleRamseyNum k) ^ 2 ≤ 25 * 54 ^ k * (k + 1).factorial := by
  have h5 := fiveCycleRamseyNum_ge_five k
  have hnot := fiveCycleRamseyNum_min k (fiveCycleRamseyNum k - 1) (by omega)
  unfold ForcesFiveCycle at hnot
  push Not at hnot
  obtain ⟨c, sym, hf⟩ := hnot
  have hub := multicolor_five_cycle_upper k c sym hf
  rw [Fintype.card_fin, Nat.sub_add_cancel (by omega)] at hub
  exact hub

theorem fiveCycleRamseyNum_upper_real (k : ℕ) :
    (fiveCycleRamseyNum k : ℝ) ≤
      5 * Real.sqrt ((54 / 5 : ℝ) ^ k * ((k + 1).factorial : ℝ)) := by
  have hnat : (5 ^ k * (fiveCycleRamseyNum k) ^ 2 : ℝ) ≤
      (25 * 54 ^ k * (k + 1).factorial : ℝ) := by
    exact_mod_cast fiveCycleRamseyNum_upper_nat k
  have h5pos : (0 : ℝ) < (5 : ℝ) ^ k := by positivity
  have hsq : ((fiveCycleRamseyNum k : ℝ)) ^ 2 ≤
      25 * (54 / 5 : ℝ) ^ k * ((k + 1).factorial : ℝ) := by
    have hdiv : ((fiveCycleRamseyNum k : ℝ)) ^ 2 ≤
        (25 * (54 : ℝ) ^ k * ((k + 1).factorial : ℝ)) / (5 : ℝ) ^ k :=
      (le_div_iff₀' h5pos).2 (by simpa [Nat.cast_mul, Nat.cast_pow] using hnat)
    calc
      ((fiveCycleRamseyNum k : ℝ)) ^ 2
          ≤ (25 * (54 : ℝ) ^ k * ((k + 1).factorial : ℝ)) / (5 : ℝ) ^ k := hdiv
      _ = 25 * ((54 : ℝ) ^ k / (5 : ℝ) ^ k) * ((k + 1).factorial : ℝ) := by ring
      _ = 25 * (54 / 5 : ℝ) ^ k * ((k + 1).factorial : ℝ) := by rw [div_pow]
  have hsqrt : (fiveCycleRamseyNum k : ℝ) ≤
      Real.sqrt (25 * ((54 / 5 : ℝ) ^ k * ((k + 1).factorial : ℝ))) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    linarith
  calc
    (fiveCycleRamseyNum k : ℝ)
        ≤ Real.sqrt (25 * ((54 / 5 : ℝ) ^ k * ((k + 1).factorial : ℝ))) := hsqrt
    _ = Real.sqrt 25 * Real.sqrt ((54 / 5 : ℝ) ^ k * ((k + 1).factorial : ℝ)) :=
        Real.sqrt_mul (by norm_num) _
    _ = 5 * Real.sqrt ((54 / 5 : ℝ) ^ k * ((k + 1).factorial : ℝ)) := by
        rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end FiveCycleBound
