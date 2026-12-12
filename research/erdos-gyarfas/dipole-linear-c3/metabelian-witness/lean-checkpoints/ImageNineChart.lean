prelude
import Init.Data.Int.DivMod.Lemmas
import TapeBranching

namespace MetabelianTape.ImageNineChart

/-- This is the single 13-node chart with J=C3², restriction
    M=((0,1),(2,1)), N(a)=(1,2), N(b)=(2,1), and start N(z)=0.
    Every nontrivial branch terminates immediately. -/
structure Row where
  a : Int
  b : Int
  e : Int
  f : Int
deriving DecidableEq, Repr

def zero : Row := ⟨0,0,0,0⟩

def diff (x y : Row) : Row :=
  ⟨x.a-y.a,x.b-y.b,x.e-y.e,x.f-y.f⟩

def image (x : Row) : Int × Int :=
  ((x.a + 2*x.b - x.e + x.f) % 3, (2*x.a + x.b + 2*x.e) % 3)

def SmallAxis (r : Row) : Prop :=
  (r.a = 0 ∧ (r.b = 1 ∨ r.b = -1 ∨ r.b = 2 ∨ r.b = -2)) ∨
  (r.b = 0 ∧ (r.a = 1 ∨ r.a = -1 ∨ r.a = 2 ∨ r.a = -2))

instance (r : Row) : Decidable (SmallAxis r) := by
  unfold SmallAxis
  infer_instance

abbrev Cell := (Bool × Bool) × Row

def starting : Cell := ((false,false),zero)

def advance (p : Cell) (color : Nat) : Cell :=
  let ((s,r),z) := p
  let (u,v) := image z
  match color with
  | 0 => ((!s,r),z)
  | 1 =>
    let da : Int := if r then 0 else 1
    let db : Int := if r then 1 else 0
    let i : Int := if r then 2 else 1
    let j : Int := if r then 1 else 2
    if s then
      -- M⁻¹ = ((1,2),(1,0)); undo the gain after subtracting its shift.
      let m := u-i
      let n := v-j
      ((false,r),⟨z.a-da,z.b-db,(z.e-m-2*n)%3,(z.f-m)%3⟩)
    else
      ((true,r),⟨z.a+da,z.b+db,(z.e+u)%3,(z.f+v)%3⟩)
  | _ => ((!s,!r),z)

def colors : List Nat := [0,1,0,1,2,0,1,2,1,0,1,0,2,1,0,2]

def data : Nat → Cell
  | 0 => starting
  | i+1 => advance (data i) (colors.getD i 0)

theorem exactReturn : data 16 = starting := by decide

theorem exactBridgeSites : ∀ i : Fin 16,
    colors.getD i.val 0 = 2 → (data i.val).1.1 = (data i.val).1.2 := by decide

/-- Literal arithmetic check of every possible same-site prefix collision.
    An N-image obstruction is direct; a small axis uses properness and
    power-of-two cancellation in the odd quotient. -/
theorem exactClashes : ∀ i j : Fin 16, i.val < j.val →
    (data i.val).1 = (data j.val).1 →
    let rel := diff (data i.val).2 (data j.val).2
    image rel ≠ (0,0) ∨ SmallAxis rel := by decide

theorem chart_sound {V : Type} (Adj : V → V → Prop) (holds : Row → Prop)
    (p : Profile (S := Bool × Bool) Adj holds)
    (exp : p.exponent = 2)
    (siteReadout : ∀ i < 16, p.site (p.vertex i) = (data i).1)
    (returnReadout : p.closeRow = diff (data 16).2 (data 0).2)
    (collisionReadout : ∀ i j, i < j → j < 16 →
      p.collisionRow i j = diff (data i).2 (data j).2)
    (zeroHolds : holds zero)
    (imageNecessary : ∀ r, holds r → image r = (0,0))
    (axisImpossible : ∀ r, SmallAxis r → ¬ holds r) :
    ExistsDyadicCycle Adj := by
  have cert : Certificate (S := Bool × Bool) Adj holds [] := by
    apply Certificate.tape p
    · intro _
      rw [returnReadout, exactReturn]
      exact zeroHolds
    · intro i j ij jn same
      have j16 : j < 16 := by simpa [exp] using jn
      have i16 : i < 16 := by omega
      have hs : (data i).1 = (data j).1 := by
        rw [← siteReadout i i16, ← siteReadout j j16]
        exact same
      have h := exactClashes ⟨i,i16⟩ ⟨j,j16⟩ ij hs
      apply Certificate.impossible
      intro rows
      have hv := rows (p.collisionRow i j) (by simp)
      rw [collisionReadout i j ij j16] at hv
      rcases h with h | h
      · exact h (imageNecessary _ hv)
      · exact axisImpossible _ h hv
  exact Certificate.sound cert (by simp [TrueRows])

/-- A realization of the formal cell arithmetic in an actual graph.
    The caller supplies only local edge transport and the affine row
    interpretation, not closure, injectivity, or a collision ledger. -/
theorem chart_sound_realization {V C : Type}
    (Adj : V → V → Prop) (holds : Row → Prop)
    (place : (Bool × Bool) → C → V) (outer : V → Bool × Bool)
    (coord : V → C) (eval : Row → C)
    (placeSite : ∀ s u, outer (place s u) = s)
    (placeCoord : ∀ s u, coord (place s u) = u)
    (holdsDiff : ∀ a b, holds (diff a b) ↔ eval a = eval b)
    (moveSound : ∀ (c : Cell) k, k < 3 → (k = 2 → c.1.1 = c.1.2) →
      Adj (place c.1 (eval c.2))
        (place (advance c k).1 (eval (advance c k).2)))
    (zeroHolds : holds zero)
    (imageNecessary : ∀ r, holds r → image r = (0,0))
    (axisImpossible : ∀ r, SmallAxis r → ¬ holds r) :
    ExistsDyadicCycle Adj := by
  let placeData (i : Nat) := place (data i).1 (eval (data i).2)
  have bounds : ∀ i : Fin 16, colors.getD i.val 0 < 3 := by decide
  let p : Profile (S := Bool × Bool) Adj holds := {
    exponent := 2
    vertex := placeData
    site := outer
    closeRow := diff (data 16).2 (data 0).2
    collisionRow := fun i j => diff (data i).2 (data j).2
    step := by
      intro i hi
      have hi16 : i < 16 := by simpa using hi
      exact moveSound (data i) (colors.getD i 0) (bounds ⟨i,hi16⟩)
        (exactBridgeSites ⟨i,hi16⟩)
    close := by
      intro _
      change place (data 16).1 (eval (data 16).2) =
        place (data 0).1 (eval (data 0).2)
      exact congrArg (fun c : Cell => place c.1 (eval c.2)) (show data 16 = data 0 from exactReturn)
    collision := by
      intro i j _ _ h
      apply (holdsDiff _ _).mpr
      have hc := congrArg coord h
      change coord (place (data i).1 (eval (data i).2)) =
        coord (place (data j).1 (eval (data j).2)) at hc
      simpa only [placeCoord] using hc
  }
  apply chart_sound Adj holds p rfl _ rfl _ zeroHolds imageNecessary axisImpossible
  · intro i _
    exact placeSite _ _
  · intro _ _ _ _
    rfl

#print axioms chart_sound_realization
#print axioms exactClashes
#print axioms chart_sound
end MetabelianTape.ImageNineChart
