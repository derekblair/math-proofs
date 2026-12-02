import Mathproofs.Combinatorics.TournamentDiameterFourModerate

/-! Exact reversal transport for the explicitly indexed fully crossed tree. -/

namespace Sumner.DiameterFour

open Sumner.MedianOrders (Tournament)
open Sumner.SignedWing (WingVertex WingArc)

def oppositeArc {V : Type*} (A : V → V → Prop) : V → V → Prop :=
  fun x y => A y x

instance oppositeArc_decidable {V : Type*} (A : V → V → Prop) [DecidableRel A] :
    DecidableRel (oppositeArc A) := fun x y => (‹DecidableRel A› y x)

theorem oppositeTournament {V : Type*} [DecidableEq V]
    {A : V → V → Prop} (T : Tournament A) :
    Tournament (oppositeArc A) :=
  ⟨T.irrefl, fun h => T.asymm h, fun h => (T.complete h).symm⟩

/-- Swap the source and sink arms and their individual attached leaves. -/
def dualVertex {a b : ℕ} (x : Fin b → ℕ) (y : Fin a → ℕ) :
    WingVertex (crossIn x) (crossOut y) → WingVertex (crossIn y) (crossOut x)
  | .heart none => .heart none
  | .heart (some (.inl j)) => .heart (some (.inr j))
  | .heart (some (.inr j)) => .heart (some (.inl j))
  | .incoming none i => Fin.elim0 i
  | .incoming (some (.inl _)) i => Fin.elim0 i
  | .incoming (some (.inr k)) i => .outgoing (some (.inl k)) i
  | .outgoing none i => Fin.elim0 i
  | .outgoing (some (.inl j)) i => .incoming (some (.inr j)) i
  | .outgoing (some (.inr _)) i => Fin.elim0 i

theorem dualVertex_involutive {a b : ℕ} (x : Fin b → ℕ) (y : Fin a → ℕ)
    (v : WingVertex (crossIn x) (crossOut y)) :
    dualVertex y x (dualVertex x y v) = v := by
  cases v with
  | heart j =>
    cases j with
    | none => rfl
    | some j => cases j <;> rfl
  | incoming j i =>
    cases j with
    | none => exact Fin.elim0 i
    | some j =>
      cases j with
      | inl j => exact Fin.elim0 i
      | inr j => rfl
  | outgoing j i =>
    cases j with
    | none => exact Fin.elim0 i
    | some j =>
      cases j with
      | inl j => rfl
      | inr j => exact Fin.elim0 i

/-- Every required arc becomes a required arc in the opposite direction. -/
theorem dualVertex_arc {a b : ℕ} (x : Fin b → ℕ) (y : Fin a → ℕ)
    {u v : WingVertex (crossIn x) (crossOut y)}
    (h : WingArc (CrossArc a b) (crossIn x) (crossOut y) u v) :
    WingArc (CrossArc b a) (crossIn y) (crossOut x)
      (dualVertex x y v) (dualVertex x y u) := by
  cases h with
  | heart h =>
    cases h with
    | source j => exact .heart (.sink j)
    | sink k => exact .heart (.source k)
  | incoming k i =>
    cases k with
    | none => exact Fin.elim0 i
    | some k =>
      cases k with
      | inl k => exact Fin.elim0 i
      | inr k => exact @WingArc.outgoing (CrossCore b a) (CrossArc b a) (crossIn y) (crossOut x) (some (Sum.inl k)) i
  | outgoing k i =>
    cases k with
    | none => exact Fin.elim0 i
    | some k =>
      cases k with
      | inl k => exact @WingArc.incoming (CrossCore b a) (CrossArc b a) (crossIn y) (crossOut x) (some (Sum.inr k)) i
      | inr k => exact Fin.elim0 i

/-- Any exact crossed-tree embedding in the reversed host, with swapped
    bundle roles, gives an actual embedding in the original host. -/
theorem embedding_of_opposite {V : Type*} [DecidableEq V]
    (A : V → V → Prop) (host : Finset V)
    {a b : ℕ} (x : Fin b → ℕ) (y : Fin a → ℕ)
    (copy : ∃ F : WingVertex (crossIn y) (crossOut x) ↪ ↥host,
      ∀ u v, WingArc (CrossArc b a) (crossIn y) (crossOut x) u v →
        oppositeArc A (F u).val (F v).val) :
    ∃ F : WingVertex (crossIn x) (crossOut y) ↪ ↥host,
      ∀ u v, WingArc (CrossArc a b) (crossIn x) (crossOut y) u v →
        A (F u).val (F v).val := by
  obtain ⟨F,hF⟩ := copy
  refine ⟨⟨fun v => F (dualVertex x y v),?_⟩,?_⟩
  · intro u v h
    have h' := congrArg (dualVertex y x) (F.injective h)
    simpa only [dualVertex_involutive] using h'
  · intro u v h
    exact hF _ _ (dualVertex_arc x y h)

#print axioms Sumner.DiameterFour.oppositeTournament
#print axioms Sumner.DiameterFour.dualVertex_involutive
#print axioms Sumner.DiameterFour.dualVertex_arc
#print axioms Sumner.DiameterFour.embedding_of_opposite

end Sumner.DiameterFour
