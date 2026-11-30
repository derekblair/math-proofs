import Mathlib.Data.Finset.Card

namespace SumnerMedian

inductive Direction | inward | outward

variable {P I V : Type*} (C : I → Type*) 

abbrev PatternVertex := P ⊕ (Σ i, C i)

def PatternArc (pArc : P → P → Prop) (cArc : ∀ i, C i → C i → Prop)
    (atSpine : I → P) (root : ∀ i, C i) (dir : I → Direction) :
    PatternVertex C (P := P) → PatternVertex C (P := P) → Prop
  | .inl x, .inl y => pArc x y
  | .inl x, .inr ⟨i,y⟩ => dir i = .outward ∧ x = atSpine i ∧ y = root i
  | .inr ⟨i,x⟩, .inl y => dir i = .inward ∧ x = root i ∧ y = atSpine i
  | .inr ⟨i,x⟩, .inr ⟨j,y⟩ => ∃ h : i = j, cArc j (h ▸ x) y

def StemPool [DecidableEq V] (arc : V → V → Bool) (host : Finset V)
    (dir : Direction) (v : V) : Finset V :=
  match dir with
  | .inward => host.filter fun x => arc x v = true
  | .outward => host.filter fun x => arc v x = true

theorem glueIndexed [DecidableEq V]
    (pArc : P → P → Prop) (cArc : ∀ i, C i → C i → Prop)
    (atSpine : I → P) (root : ∀ i, C i) (dir : I → Direction)
    (arc : V → V → Bool) (spine : P → V) (branch : ∀ i, C i → V)
    (host chosen : I → Finset V)
    (g₀ : Function.Injective spine)
    (g₁ : ∀ i, Function.Injective (branch i))
    (g₂ : ∀ i j, i ≠ j → Disjoint (chosen i) (chosen j))
    (g₃ : ∀ i x, branch i x ∈ chosen i)
    (g₄ : ∀ i x, spine x ∉ chosen i)
    (g₅ : ∀ i, chosen i ⊆ StemPool arc (host i) (dir i) (spine (atSpine i)))
    (pOK : ∀ x y, pArc x y → arc (spine x) (spine y) = true)
    (cOK : ∀ i x y, cArc i x y → arc (branch i x) (branch i y) = true) :
    ∃ f : PatternVertex C (P := P) → V,
      Function.Injective f ∧ (∀ x y, PatternArc C pArc cArc atSpine root dir x y →
        arc (f x) (f y) = true) ∧
      (∀ x, f (.inl x) = spine x) ∧ (∀ i x, f (.inr ⟨i,x⟩) = branch i x) := by
  let f : PatternVertex C (P := P) → V := Sum.elim spine (fun s => branch s.1 s.2)
  refine ⟨f, ?_, ?_, fun _ => rfl, fun _ _ => rfl⟩
  · classical
    intro x y heq
    rcases x with x | ⟨i,x⟩ <;> rcases y with y | ⟨j,y⟩
    · exact congrArg Sum.inl (g₀ heq)
    · change spine x = branch j y at heq
      exact (g₄ j x (heq.symm ▸ g₃ j y)).elim
    · change branch i x = spine y at heq
      exact (g₄ i y (heq ▸ g₃ i x)).elim
    · change branch i x = branch j y at heq
      by_cases h : i = j
      · subst j
        exact congrArg (fun z : C i => (Sum.inr (Sigma.mk i z) : PatternVertex C (P := P))) (g₁ i heq)
      · exact ((Finset.disjoint_left.mp (g₂ i j h)) (g₃ i x) (heq.symm ▸ g₃ j y)).elim
  · intro x y h
    rcases x with x | ⟨i,x⟩ <;> rcases y with y | ⟨j,y⟩
    · exact pOK x y h
    · change dir j = .outward ∧ x = atSpine j ∧ y = root j at h
      rcases h with ⟨hd,rfl,rfl⟩
      have he := g₅ j (g₃ j (root j))
      simp only [StemPool, hd] at he
      exact (Finset.mem_filter.mp he).2
    · change dir i = .inward ∧ x = root i ∧ y = atSpine i at h
      rcases h with ⟨hd,rfl,rfl⟩
      have he := g₅ i (g₃ i (root i))
      simp only [StemPool, hd] at he
      exact (Finset.mem_filter.mp he).2
    · change ∃ h : i = j, cArc j (h ▸ x) y at h
      rcases h with ⟨rfl,h⟩
      exact cOK i x y h

#print axioms glueIndexed
end SumnerMedian
