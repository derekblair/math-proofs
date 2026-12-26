import Mathlib

open scoped BigOperators

namespace IntervalFactorClique

variable {V F : Type*} (A : V → Type*) (scope : F → Finset V)

def Local (i : F) := (v : {v // v ∈ scope i}) → A v.1

def restrict (x : (v : V) → A v) (i : F) : Local A scope i :=
  fun v => x v.1

/-- Distinct factor choices are checked on every variable shared by their scopes.
Requiring the equality also for i=j adds nothing. -/
def Compatible (localFns : (i : F) → Local A scope i) : Prop :=
  ∀ i j v (hi : v ∈ scope i) (hj : v ∈ scope j),
    localFns i ⟨v,hi⟩ = localFns j ⟨v,hj⟩

theorem restrict_compatible (x : (v : V) → A v) :
    Compatible A scope (restrict A scope x) := fun _ _ _ _ _ => rfl

noncomputable def assemble (covers : ∀ v, ∃ i, v ∈ scope i)
    (localFns : (i : F) → Local A scope i) : (v : V) → A v :=
  fun v => localFns (Classical.choose (covers v)) ⟨v, Classical.choose_spec (covers v)⟩

theorem restrict_assemble (covers : ∀ v, ∃ i, v ∈ scope i)
    (localFns : (i : F) → Local A scope i) (ok : Compatible A scope localFns) :
    restrict A scope (assemble A scope covers localFns) = localFns := by
  funext i v
  exact ok _ _ v.1 _ v.2

@[simp] theorem assemble_restrict (covers : ∀ v, ∃ i, v ∈ scope i)
    (x : (v : V) → A v) : assemble A scope covers (restrict A scope x) = x := rfl

def ColoredClique (weight : (i : F) → Local A scope i → ℕ) :=
  {picks : (i : F) → (l : Local A scope i) × Fin (weight i l) //
    Compatible A scope (fun i => (picks i).1)}

def FixedFiber (weight : (i : F) → Local A scope i → ℕ) (x : (v : V) → A v) :=
  (i : F) → Fin (weight i (restrict A scope x i))

/-- Actual colorful choices of one copied local assignment per factor,
pairwise compatible, are exactly a global assignment together with one
independent witness index per factor. Fin 0 imposes exact empty-fiber behavior. -/
noncomputable def cliqueEquiv (weight : (i : F) → Local A scope i → ℕ)
    (covers : ∀ v, ∃ i, v ∈ scope i) :
    ColoredClique A scope weight ≃ (x : (v : V) → A v) × FixedFiber A scope weight x where
  toFun z := by
    let l := fun i => (z.1 i).1
    let x := assemble A scope covers l
    have e : restrict A scope x = l := restrict_assemble A scope covers l z.2
    exact ⟨x, fun i => Fin.cast (congrArg (weight i) (congrFun e i)).symm (z.1 i).2⟩
  invFun z := ⟨fun i => ⟨restrict A scope z.1 i,z.2 i⟩, restrict_compatible A scope z.1⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    apply Sigma.ext
    · exact congrFun (restrict_assemble A scope covers (fun j => (z.1 j).1) z.2) i
    · apply (Fin.heq_ext_iff (congrArg (weight i) (congrFun (restrict_assemble A scope covers (fun j => (z.1 j).1) z.2) i))).2
      rfl
  right_inv z := by
    apply Sigma.ext
    · rfl
    · rfl

/-- The diagonal compatibility tests add no requirements to an ordinary
different-colors compatibility graph. -/
theorem compatible_iff_distinct (l : (i : F) → Local A scope i) :
    Compatible A scope l ↔
      ∀ i j, i ≠ j → ∀ v (hi : v ∈ scope i) (hj : v ∈ scope j),
        l i ⟨v,hi⟩ = l j ⟨v,hj⟩ := by
  constructor
  · exact fun h i j _ => h i j
  · intro h i j v hi hj
    by_cases e : i = j
    · subst j
      rfl
    · exact h i j e v hi hj

theorem weighted_count [Fintype F] [Fintype ((v : V) → A v)]
    (weight : (i : F) → Local A scope i → ℕ)
    (covers : ∀ v, ∃ i, v ∈ scope i) :
    Nat.card (ColoredClique A scope weight) =
      ∑ x : ((v : V) → A v), ∏ i, weight i (restrict A scope x i) := by
  have hin (x : (v : V) → A v) : Finite (FixedFiber A scope weight x) := by
    unfold FixedFiber
    infer_instance
  rw [Nat.card_congr (cliqueEquiv A scope weight covers), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro x _
  rw [FixedFiber, Nat.card_pi]
  simp

#print axioms cliqueEquiv
#print axioms compatible_iff_distinct
#print axioms weighted_count
end IntervalFactorClique
