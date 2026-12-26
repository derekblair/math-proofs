import Mathlib

namespace BalanceFromSwap

variable {V : Type*} [PartialOrder V] [Fintype V]

abbrev Position (V : Type*) [Fintype V] := V ≃ Fin (Fintype.card V)

def Extension (V : Type*) [PartialOrder V] [Fintype V] :=
  {p : Position V // StrictMono p}

def Before (u v : V) :=
  {p : Extension V // p.val u < p.val v}

/-- Pull back a linear extension along an order automorphism. -/
def pullback (g : V ≃o V) (p : Extension V) : Extension V :=
  ⟨g.toEquiv.trans p.val, fun _ _ h => p.property (g.strictMono h)⟩

/-- Swapping the two labels through a genuine order automorphism gives
a bijection of the two oriented sets of linear extensions. -/
def swapEquiv (g : V ≃o V) {u v : V} (hu : g u = v) (hv : g v = u) :
    Before u v ≃ Before v u where
  toFun p := ⟨pullback g p.val, by
    change p.val.val (g v) < p.val.val (g u)
    simpa [hu,hv] using p.property⟩
  invFun p := ⟨pullback g.symm p.val, by
    have h1 : g.symm u = v := (g.symm_apply_eq).mpr hv.symm
    have h2 : g.symm v = u := (g.symm_apply_eq).mpr hu.symm
    change p.val.val (g.symm u) < p.val.val (g.symm v)
    simpa [h1,h2] using p.property⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change p.val.val (g (g.symm x)) = p.val.val x
    rw [g.apply_symm_apply]
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change p.val.val (g.symm (g x)) = p.val.val x
    rw [g.symm_apply_apply]

/-- Orientations exhaust all linear extensions when the labels differ. -/
noncomputable def partition {u v : V} (hne : u ≠ v) :
    Extension V ≃ Before u v ⊕ Before v u where
  toFun p := if h : p.val u < p.val v then .inl ⟨p,h⟩ else
    .inr ⟨p, lt_of_le_of_ne (le_of_not_gt h) (fun eq => hne (p.val.injective eq.symm))⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv p := by
    dsimp
    split <;> rfl
  right_inv p := by
    rcases p with p | p
    · simp [Sum.elim, p.property]; rfl
    · simp [Sum.elim, not_lt_of_ge p.property.le]; rfl

theorem exactHalf (g : V ≃o V) {u v : V} (hne : u ≠ v) (hu : g u = v)
    (hv : g v = u) :
    Nat.card (Before u v) = Nat.card (Before v u) ∧
      Nat.card (Extension V) = 2 * Nat.card (Before u v) := by
  classical
  let : Finite (Extension V) := inferInstanceAs (Finite {p : Position V // StrictMono p})
  let : Finite (Before u v) := inferInstanceAs (Finite {p : Extension V // p.val u < p.val v})
  let : Finite (Before v u) := inferInstanceAs (Finite {p : Extension V // p.val v < p.val u})
  have h := Nat.card_congr (swapEquiv g hu hv)
  refine ⟨h,?_⟩
  rw [Nat.card_congr (partition hne), Nat.card_sum, ← h, two_mul]

#print axioms swapEquiv
#print axioms partition
#print axioms exactHalf
end BalanceFromSwap
