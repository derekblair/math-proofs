import Lean.Util.CollectAxioms
import MathProofs.C16Sharp

/-! Check the headline of PR #193 with all predicates expanded, at its stated
threshold and at the general threshold, then inspect every declaration of every
imported project module, including private ones. -/

/-- The headline of PR #193: for every `Δ ≥ 42` the exact maximum is `15Δ - 105`. -/
example (Δ : ℕ) (lo : 42 ≤ Δ) :
    IsGreatest {m : ℕ |
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
        (F : Finset (Sym2 V)),
        (∀ v, G.degree v ≤ Δ) ∧
        (¬ ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 16) ∧
        F ⊆ G.edgeFinset ∧
        (∀ ⦃a b c d : V⦄, s(a,b) ∈ F → s(c,d) ∈ F →
          a = c ∨ a = d ∨ b = c ∨ b = d ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d) ∧
        F.card = m} (15 * Δ - 105) :=
  C16Sharp.sharp_from_42 Δ lo

/-- The same maximum from the general threshold `f(8) = 30`. -/
example (Δ : ℕ) (lo : 30 ≤ Δ) :
    IsGreatest {m : ℕ |
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
        (F : Finset (Sym2 V)),
        (∀ v, G.degree v ≤ Δ) ∧
        (¬ ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 16) ∧
        F ⊆ G.edgeFinset ∧
        (∀ ⦃a b c d : V⦄, s(a,b) ∈ F → s(c,d) ∈ F →
          a = c ∨ a = d ∨ b = c ∨ b = d ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d) ∧
        F.card = m} (15 * Δ - 105) :=
  C16Sharp.sharp Δ lo

/-- The same maximum at the stated threshold, written as the general theorem
writes it. The degree hypothesis is the general threshold. -/
example (Δ : ℕ) (lo : 42 ≤ Δ) :
    IsGreatest {m : ℕ |
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
        (F : Finset (Sym2 V)),
        (∀ v, G.degree v ≤ Δ) ∧
        (¬ ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 16) ∧
        F ⊆ G.edgeFinset ∧
        (∀ ⦃a b c d : V⦄, s(a,b) ∈ F → s(c,d) ∈ F →
          a = c ∨ a = d ∨ b = c ∨ b = d ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d) ∧
        F.card = m} ((2 * 8 - 1) * (Δ - 8 + 1)) :=
  EvenCycleSharp.sharp 8 Δ (by decide) (by rw [C16Sharp.threshR1_eight]; omega)

/-- The upper bound alone, in any finite vertex universe, with the strong-clique
condition written out. -/
example {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) (lo : 30 ≤ Δ) (cap : ∀ v, G.degree v ≤ Δ)
    (free : ¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 16)
    (F : Finset (Sym2 V)) (sub : F ⊆ G.edgeFinset)
    (pair : ∀ ⦃a b c d : V⦄, s(a,b) ∈ F → s(c,d) ∈ F →
      a = c ∨ a = d ∨ b = c ∨ b = d ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d) :
    F.card ≤ 15 * Δ - 105 :=
  C16Sharp.upper lo cap free sub pair

/-- The attaining graph of the dossier, as the library constructs it: fifteen
core vertices and `r` private leaves at each. Every degree is at most `14 + r`
and the edge count is exactly `105 + 15r`, the lower-bound facts the dossier
records for its own construction. -/
example (r : ℕ) : (EvenCycleSharp.Hairy.graph 15 r).edgeFinset.card = 105 + 15 * r := by
  have h := EvenCycleSharp.Hairy.two_mul_edge_count 15 r
  omega

example (r : ℕ) : ∀ v, (EvenCycleSharp.Hairy.graph 15 r).degree v ≤ 14 + r :=
  EvenCycleSharp.Hairy.degree_le 15 r

/-- The general threshold at `k = 8`, and the maximum at the stated threshold,
at the general threshold and at a larger cap. -/
example : KGLow.threshR1 8 = 30 := rfl
example : IsGreatest (EvenCycleSharp.sizes 8 42) 525 := C16Sharp.sharp_from_42 42 le_rfl
example : IsGreatest (EvenCycleSharp.sizes 8 30) 345 := C16Sharp.sharp 30 le_rfl
example : IsGreatest (EvenCycleSharp.sizes 8 1000) 14895 := C16Sharp.sharp 1000 (by decide)

#check C16Sharp.threshR1_eight
#check C16Sharp.value
#check C16Sharp.upper
#check C16Sharp.attains
#check C16Sharp.sharp
#check C16Sharp.sharp_from_42
#print axioms CCKP43.cckp_lemma43_card_le
#print axioms KGen.tutte_berge_exists_strongClique
#print axioms KGLow.woodall_thm4_c2kfree
#print axioms KGLow.c2kfree_strongClique_le
#print axioms EvenCycleSharp.strong_iff
#print axioms EvenCycleSharp.Hairy.degree_le
#print axioms EvenCycleSharp.Hairy.two_mul_edge_count
#print axioms EvenCycleSharp.Hairy.strong
#print axioms EvenCycleSharp.Hairy.cycle_free
#print axioms EvenCycleSharp.upper
#print axioms EvenCycleSharp.attains
#print axioms EvenCycleSharp.sharp
#print axioms C16Sharp.threshR1_eight
#print axioms C16Sharp.value
#print axioms C16Sharp.upper
#print axioms C16Sharp.attains
#print axioms C16Sharp.sharp
#print axioms C16Sharp.sharp_from_42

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
  if mods != 52 || decls == 0 then throwError "Expected 52 project modules, found {mods}"
  IO.println s!"modules={mods} declarations={decls} theorems={thms} axioms={seen}"
