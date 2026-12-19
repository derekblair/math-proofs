import Lean.Util.CollectAxioms
import MathProofs.EvenCycleSharp

/-! Check the exact maximum with all predicates expanded, at the general threshold
and at every threshold stated for the even-cycle problem, then inspect every
declaration of every imported project module, including private ones. -/

/-- The general threshold, written out. -/
example (k : ℕ) : KGLow.threshR1 k = if k ≤ 9 then 4 * k - 2 else 22 * k / 5 - 4 := rfl

/-- The exact maximum from the general threshold, for every `k ≥ 3`. -/
example (k Δ : ℕ) (hk : 3 ≤ k) (lo : KGLow.threshR1 k ≤ Δ) :
    IsGreatest {m : ℕ |
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
        (F : Finset (Sym2 V)),
        (∀ v, G.degree v ≤ Δ) ∧
        (¬ ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 2 * k) ∧
        F ⊆ G.edgeFinset ∧
        (∀ ⦃a b c d : V⦄, s(a,b) ∈ F → s(c,d) ∈ F →
          a = c ∨ a = d ∨ b = c ∨ b = d ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d) ∧
        F.card = m} ((2 * k - 1) * (Δ - k + 1)) :=
  EvenCycleSharp.sharp k Δ hk lo

/-- The same maximum, written as `(2k - 1)Δ - binom(2k - 1, 2)`. -/
example (k Δ : ℕ) (hk : 3 ≤ k) (lo : KGLow.threshR1 k ≤ Δ) :
    IsGreatest {m : ℕ |
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
        (F : Finset (Sym2 V)),
        (∀ v, G.degree v ≤ Δ) ∧
        (¬ ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 2 * k) ∧
        F ⊆ G.edgeFinset ∧
        (∀ ⦃a b c d : V⦄, s(a,b) ∈ F → s(c,d) ∈ F →
          a = c ∨ a = d ∨ b = c ∨ b = d ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d) ∧
        F.card = m} ((2 * k - 1) * Δ - (2 * k - 1).choose 2) :=
  EvenCycleSharp.sharp_sub k Δ hk lo

/-- The headline of PR #192: `7(k - 1) - max(1, ⌊(k - 1)/100⌋)` for every `k ≥ 4`,
with the value written as `(2k - 1)Δ - binom(2k - 1, 2)`. -/
example (k Δ : ℕ) (hk : 4 ≤ k) (lo : 7 * (k - 1) - max 1 ((k - 1) / 100) ≤ Δ) :
    IsGreatest {m : ℕ |
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
        (F : Finset (Sym2 V)),
        (∀ v, G.degree v ≤ Δ) ∧
        (¬ ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 2 * k) ∧
        F ⊆ G.edgeFinset ∧
        (∀ ⦃a b c d : V⦄, s(a,b) ∈ F → s(c,d) ∈ F →
          a = c ∨ a = d ∨ b = c ∨ b = d ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d) ∧
        F.card = m} ((2 * k - 1) * Δ - (2 * k - 1).choose 2) :=
  EvenCycleSharp.sharp_hundred_sub k Δ hk lo

/-- The same headline with the value written as `(2k - 1)(Δ - k + 1)`. -/
example (k Δ : ℕ) (hk : 4 ≤ k) (lo : 7 * (k - 1) - max 1 ((k - 1) / 100) ≤ Δ) :
    IsGreatest (EvenCycleSharp.sizes k Δ) ((2 * k - 1) * (Δ - k + 1)) :=
  EvenCycleSharp.sharp_hundred k Δ hk lo

/-- `7K - ⌊131K/250⌋ + 1` with `K = k - 1 ≥ 1000`. -/
example (k Δ : ℕ) (hk : 1001 ≤ k) (lo : 7 * (k - 1) - 131 * (k - 1) / 250 + 1 ≤ Δ) :
    IsGreatest {m : ℕ |
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
        (F : Finset (Sym2 V)),
        (∀ v, G.degree v ≤ Δ) ∧
        (¬ ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 2 * k) ∧
        F ⊆ G.edgeFinset ∧
        (∀ ⦃a b c d : V⦄, s(a,b) ∈ F → s(c,d) ∈ F →
          a = c ∨ a = d ∨ b = c ∨ b = d ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d) ∧
        F.card = m} ((2 * k - 1) * (Δ - k + 1)) :=
  EvenCycleSharp.sharp_131_250 k Δ hk lo

/-- `7K - ⌊K/56⌋ + 1` with `K = k - 1 ≥ 200`. -/
example (k Δ : ℕ) (hk : 201 ≤ k) (lo : 7 * (k - 1) - (k - 1) / 56 + 1 ≤ Δ) :
    IsGreatest (EvenCycleSharp.sizes k Δ) ((2 * k - 1) * (Δ - k + 1)) :=
  EvenCycleSharp.sharp_fifty_six k Δ hk lo

/-! The remaining stated thresholds of the dossier, each at least `6(k - 1)`
and hence at least the general threshold. -/
section
open EvenCycleSharp
variable (k Δ : ℕ)

/-- The square-root cutoff `7K - max(1, ⌊⌊√K⌋/80⌋)` for `k ≥ 4`. -/
example (hk : 4 ≤ k) (lo : 7 * (k - 1) - max 1 (Nat.sqrt (k - 1) / 80) ≤ Δ) :
    IsGreatest (sizes k Δ) ((2 * k - 1) * (Δ - k + 1)) := by
  have h := Nat.sqrt_le_self (k - 1)
  exact sharp_of_six k Δ (by omega) (by omega)

example (hk : 1001 ≤ k) (lo : 7 * (k - 1) - 51 * (k - 1) / 100 + 1 ≤ Δ) :
    IsGreatest (sizes k Δ) ((2 * k - 1) * (Δ - k + 1)) := sharp_of_six k Δ (by omega) (by omega)
example (hk : 201 ≤ k) (lo : 7 * (k - 1) - (k - 1) / 2 + 1 ≤ Δ) :
    IsGreatest (sizes k Δ) ((2 * k - 1) * (Δ - k + 1)) := sharp_of_six k Δ (by omega) (by omega)
example (hk : 201 ≤ k) (lo : 7 * (k - 1) - (2 * (k - 1) - 17) / 6 + 1 ≤ Δ) :
    IsGreatest (sizes k Δ) ((2 * k - 1) * (Δ - k + 1)) := sharp_of_six k Δ (by omega) (by omega)
example (hk : 201 ≤ k) (lo : 7 * (k - 1) - (2 * (k - 1) - 7) / 8 + 1 ≤ Δ) :
    IsGreatest (sizes k Δ) ((2 * k - 1) * (Δ - k + 1)) := sharp_of_six k Δ (by omega) (by omega)
example (hk : 201 ≤ k) (lo : 7 * (k - 1) - (k - 1) / 31 + 1 ≤ Δ) :
    IsGreatest (sizes k Δ) ((2 * k - 1) * (Δ - k + 1)) := sharp_of_six k Δ (by omega) (by omega)
example (hk : 201 ≤ k) (lo : 7 * (k - 1) - (k - 1) / 48 + 1 ≤ Δ) :
    IsGreatest (sizes k Δ) ((2 * k - 1) * (Δ - k + 1)) := sharp_of_six k Δ (by omega) (by omega)
example (hk : 4 ≤ k) (lo : 7 * (k - 1) - max 1 ((k - 1) / 256) ≤ Δ) :
    IsGreatest (sizes k Δ) ((2 * k - 1) * (Δ - k + 1)) :=
  sharp_hundred k Δ hk (le_trans (by
    rcases le_total ((k - 1) / 100) 1 with h | h <;>
    rcases le_total ((k - 1) / 256) 1 with h' | h' <;>
    simp only [max_eq_left, max_eq_right, h, h'] <;> omega) lo)
example (hk : 3 ≤ k) (lo : 7 * (k - 1) - 1 ≤ Δ) :
    IsGreatest (sizes k Δ) ((2 * k - 1) * (Δ - k + 1)) := sharp_of_six k Δ hk (by omega)
example (hk : 3 ≤ k) (lo : 8 * (k - 1) ≤ Δ) :
    IsGreatest (sizes k Δ) ((2 * k - 1) * (Δ - k + 1)) := sharp_of_six k Δ hk (by omega)
example (hk : 3 ≤ k) (lo : (2 * k - 1).choose 2 + 4 * (2 * k - 1) - 5 ≤ Δ) :
    IsGreatest (sizes k Δ) ((2 * k - 1) * (Δ - k + 1)) := sharp_of_six k Δ hk (by omega)
end

/-- The selection form, with `StrongSelection` written out. -/
example {W : Type} [Fintype W] (G H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G)
    (hS : ∀ {a x b y : W}, H.Adj a x → H.Adj b y →
      a ≠ b → a ≠ y → x ≠ b → x ≠ y →
      G.Adj a b ∨ G.Adj a y ∨ G.Adj x b ∨ G.Adj x y)
    (k Δ : ℕ) (hk : 4 ≤ k) (hD : 7*(k-1)-max 1 ((k-1)/100) ≤ Δ)
    (hno : ¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a, G.degree a ≤ Δ) :
    H.edgeFinset.card+(2*k-1).choose 2 ≤ (2*k-1)*Δ :=
  EvenCycleSharp.strong_clique_upper_hundred G H hHG hS k Δ hk hD hno hd

/-- The attaining graph of PR #192 in the selection form, with `StrongSelection`
written out. -/
example (k Δ : ℕ) (hk : 4 ≤ k) (hD : 7*(k-1)-max 1 ((k-1)/100) ≤ Δ) :
    let n := 2*k-1
    let r := Δ-(n-1)
    let G := EvenCycleSharp.Hairy.graph n r
    (∀ v, G.degree v ≤ Δ) ∧
      (∀ {a x b y : EvenCycleSharp.Hairy.V n r}, G.Adj a x → G.Adj b y →
        a ≠ b → a ≠ y → x ≠ b → x ≠ y →
        G.Adj a b ∨ G.Adj a y ∨ G.Adj x b ∨ G.Adj x y) ∧
      (¬ ∃ x : EvenCycleSharp.Hairy.V n r, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k) ∧
      G.edgeFinset.card+n.choose 2 = n*Δ :=
  EvenCycleSharp.strong_clique_attainment_hundred k Δ hk hD

/-! Values at small and large parameters. At `k = 4` the general threshold is 14
and the threshold of PR #192 is 20. -/
example : KGLow.threshR1 4 = 14 := rfl
example : KGLow.threshR1 1001 = 4400 := rfl
example : IsGreatest (EvenCycleSharp.sizes 4 14) 77 :=
  EvenCycleSharp.sharp 4 14 (by decide) le_rfl
example : IsGreatest (EvenCycleSharp.sizes 4 20) 119 :=
  EvenCycleSharp.sharp_hundred 4 20 (by decide) (by decide)
example : IsGreatest (EvenCycleSharp.sizes 4 20) (7 * 20 - 21) :=
  EvenCycleSharp.sharp_hundred_sub 4 20 (by decide) (by decide)
example : IsGreatest (EvenCycleSharp.sizes 1001 6477) 10959477 :=
  EvenCycleSharp.sharp_131_250 1001 6477 (by decide) (by decide)

#check EvenCycleSharp.sharp
#check EvenCycleSharp.sharp_sub
#check EvenCycleSharp.sharp_131_250
#check EvenCycleSharp.sharp_hundred
#check EvenCycleSharp.sharp_hundred_sub
#check EvenCycleSharp.sharp_fifty_six
#check EvenCycleSharp.strong_clique_upper_hundred
#check EvenCycleSharp.strong_clique_attainment_hundred
#check EvenCycleSharp.strong_clique_upper_fifty_six
#check EvenCycleSharp.strong_clique_attainment_fifty_six
#print axioms CCKP43.cckp_lemma43_card_le
#print axioms KGen.tutte_berge_exists_strongClique
#print axioms KGLow.woodall_thm4_c2kfree
#print axioms KGen.weighted_cycle_ham_avg
#print axioms KGen.even_weight_cycle_interpolation
#print axioms KGLow.largeT_cpw_bound
#print axioms KGLow.common_neighbors_ge_of_nonadj_sharp
#print axioms KGLow.c2k_of_staircase_simpleCycle_2k
#print axioms KGLow.smallT_refute
#print axioms KGLow.c2kfree_strongClique_le
#print axioms EvenCycleSharp.strong_iff
#print axioms EvenCycleSharp.Hairy.degree_le
#print axioms EvenCycleSharp.Hairy.two_mul_edge_count
#print axioms EvenCycleSharp.Hairy.strong
#print axioms EvenCycleSharp.Hairy.cycle_free
#print axioms EvenCycleSharp.threshold_le_six
#print axioms EvenCycleSharp.value_add
#print axioms EvenCycleSharp.upper
#print axioms EvenCycleSharp.attains
#print axioms EvenCycleSharp.sharp
#print axioms EvenCycleSharp.sharp_sub
#print axioms EvenCycleSharp.sharp_of_six
#print axioms EvenCycleSharp.hundred_degree_ge
#print axioms EvenCycleSharp.sharp_hundred
#print axioms EvenCycleSharp.sharp_hundred_sub
#print axioms EvenCycleSharp.sharp_fifty_six
#print axioms EvenCycleSharp.sharp_131_250
#print axioms EvenCycleSharp.strong_of_selection
#print axioms EvenCycleSharp.upper_selection
#print axioms EvenCycleSharp.hairy_selection_facts
#print axioms EvenCycleSharp.strong_clique_upper_hundred
#print axioms EvenCycleSharp.strong_clique_attainment_hundred
#print axioms EvenCycleSharp.strong_clique_upper_fifty_six
#print axioms EvenCycleSharp.strong_clique_attainment_fifty_six

open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut seen : Array Name := #[]
  let mut decls := 0
  let mut thms := 0
  let mut mods := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`MathProofs).isPrefixOf name then
      mods := mods + 1
      let before := thms
      for n in data.constNames do
        decls := decls + 1
        if (← getConstInfo n).isTheorem then thms := thms + 1
        if (← getConstInfo n) matches .axiomInfo _ then
          throwError "Project axiom {n}"
        for a in (← collectAxioms n) do
          unless [`propext,`Classical.choice,`Quot.sound].contains a do
            throwError "Nonstandard dependency {a} from {n}"
          unless seen.contains a do seen := seen.push a
      IO.println s!"checked {name} {data.constNames.size} {thms - before}"
  if mods != 51 || decls == 0 then throwError "Expected 51 project modules, found {mods}"
  IO.println s!"modules={mods} declarations={decls} theorems={thms} axioms={seen}"
