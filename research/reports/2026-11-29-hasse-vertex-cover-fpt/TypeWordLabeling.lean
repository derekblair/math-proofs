import Mathlib

namespace TypeWordLabeling

def Respecting {P V T : Type*} (word : P → T) (kind : V → T) :=
  {e : P ≃ V // ∀ p, kind (e p) = word p}

abbrev Fiber {A T : Type*} (f : A → T) (t : T) := {x : A // f x = t}

/-- Restrict a global type-respecting labeling to one type. -/
def restrict {P V T : Type*} {word : P → T} {kind : V → T}
    (e : Respecting word kind) (t : T) : Fiber word t ≃ Fiber kind t :=
  e.val.subtypeEquiv (fun p => by change word p = t ↔ kind (e.val p) = t; rw [e.property p])

/-- Glue the individual fiber bijections into a global labeling. -/
def glue {P V T : Type*} {word : P → T} {kind : V → T}
    (f : (t : T) → Fiber word t ≃ Fiber kind t) : Respecting word kind :=
  ⟨(Equiv.sigmaFiberEquiv word).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv kind)),
    fun p => (f (word p) ⟨p, rfl⟩).property⟩

/-- A type-respecting bijection is exactly a family of bijections in the fibers. -/
def labelingEquiv {P V T : Type*} (word : P → T) (kind : V → T) :
    Respecting word kind ≃ ((t : T) → Fiber word t ≃ Fiber kind t) where
  toFun := restrict
  invFun := glue
  left_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro p
    rfl
  right_inv f := by
    funext t
    apply Equiv.ext
    intro p
    rcases p with ⟨p, rfl⟩
    rfl


instance respectingFintype {P V T : Type*}
    [Fintype P] [Fintype V] [DecidableEq P] [DecidableEq V] [DecidableEq T]
    (word : P → T) (kind : V → T) : Fintype (Respecting word kind) :=
  inferInstanceAs (Fintype {e : P ≃ V // ∀ p, kind (e p) = word p})

/-- The number of labelings of the fixed type word is the product of the
factorials of the type multiplicities, including multiplicity zero. -/
theorem card_labelings {P V T : Type*}
    [Fintype P] [Fintype V] [Fintype T] [DecidableEq P] [DecidableEq V] [DecidableEq T]
    (word : P → T) (kind : V → T)
    (multiplicities : ∀ t, Fintype.card (Fiber word t) = Fintype.card (Fiber kind t)) :
    Fintype.card (Respecting word kind) = ∏ t, (Fintype.card (Fiber kind t)).factorial := by
  rw [Fintype.card_congr (labelingEquiv word kind), Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro t _
  let e : Fiber word t ≃ Fiber kind t := Fintype.equivOfCardEq (multiplicities t)
  exact (Fintype.card_congr (Equiv.equivCongr e (Equiv.refl (Fiber kind t)))).trans
    Fintype.card_perm

#print axioms card_labelings
#print axioms labelingEquiv
end TypeWordLabeling
