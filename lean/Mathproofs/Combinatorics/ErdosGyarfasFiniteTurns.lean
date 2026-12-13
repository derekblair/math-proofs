import Lean

/-!
Finite/local layer of the near-girth argument. This file gives no theorem
about adjacency, graph girth, or the existence of specified cycles.
-/

namespace NearGirthFiniteTurns

universe u

/-- A continuation relation with both coordinate projections surjective
has two entries opposite at both endpoints. -/
theorem opposite_turn_pairs
    (P : Bool → Bool → Prop)
    (row : ∀ x, ∃ y, P x y)
    (col : ∀ y, ∃ x, P x y) :
    (P false false ∧ P true true) ∨
    (P false true ∧ P true false) := by
  obtain ⟨x, hx⟩ := row false
  obtain ⟨y, hy⟩ := row true
  cases x <;> cases y
  · obtain ⟨z, hz⟩ := col true
    cases z
    · exact Or.inr ⟨hz, hy⟩
    · exact Or.inl ⟨hx, hz⟩
  · exact Or.inl ⟨hx, hy⟩
  · exact Or.inr ⟨hx, hy⟩
  · obtain ⟨z, hz⟩ := col false
    cases z
    · exact Or.inl ⟨hz, hy⟩
    · exact Or.inr ⟨hx, hz⟩

inductive Port where
  | a
  | b
  | c
  deriving DecidableEq

/-- The turns observed among the specified cycles incident to a
maximum-degree-three vertex. -/
structure TurnTable where
  ab : Prop
  ac : Prop
  bc : Prop

namespace TurnTable

/-- Two distinct ports can be traversed consecutively in some
specified cycle. -/
def allowed (T : TurnTable) : Port → Port → Prop
  | .a, .b => T.ab
  | .b, .a => T.ab
  | .a, .c => T.ac
  | .c, .a => T.ac
  | .b, .c => T.bc
  | .c, .b => T.bc
  | _, _ => False

/-- Both possible continuations of the port occur. -/
def flexible (T : TurnTable) : Port → Prop
  | .a => T.ab ∧ T.ac
  | .b => T.ab ∧ T.bc
  | .c => T.ac ∧ T.bc

def Two (T : TurnTable) : Prop :=
  (T.ab ∧ T.ac ∧ ¬ T.bc) ∨
  (T.ab ∧ T.bc ∧ ¬ T.ac) ∨
  (T.ac ∧ T.bc ∧ ¬ T.ab)

def Three (T : TurnTable) : Prop := T.ab ∧ T.ac ∧ T.bc

/-- At a two-turn vertex, exactly one port is flexible. -/
theorem two_flexible_unique (T : TurnTable) (h : T.Two) :
    ∀ p q, T.flexible p → T.flexible q → p = q := by
  intro p q hp hq
  unfold Two at h
  rcases h with h | h | h <;>
    rcases h with ⟨h1, h2, h3⟩ <;>
    cases p <;> cases q <;> simp_all [flexible]

/-- Every traversed turn through a two-turn vertex uses its
unique flexible port. -/
theorem two_allowed_uses_flexible (T : TurnTable) (h : T.Two)
    (p q : Port) (hpq : T.allowed p q) :
    T.flexible p ∨ T.flexible q := by
  unfold Two at h
  rcases h with h | h | h <;>
    rcases h with ⟨h1, h2, h3⟩ <;>
    cases p <;> cases q <;> simp_all [allowed, flexible]

/-- At a three-turn vertex every port is flexible. -/
theorem three_all_flexible (T : TurnTable) (h : T.Three) (p : Port) :
    T.flexible p := by
  unfold Three at h
  obtain ⟨hab, hac, hbc⟩ := h
  cases p <;> simp_all [flexible]

end TurnTable

/-- Record a directed route as the list of vertices visited after the
current one. It stops at the first hit of origin, including that hit.
It need not be otherwise simple. -/
def FirstReturn {V : Type u} (R : V → V → Prop) (origin : V) :
    V → List V → Prop
  | _, [] => False
  | x, y :: ys =>
      R x y ∧ ((y = origin ∧ ys = []) ∨
        (y ≠ origin ∧ FirstReturn R origin y ys))

/-- A deterministic successor relation has at most one finite first
return route from a given start. There is no equal-length assumption. -/
theorem first_return_unique {V : Type u} (R : V → V → Prop)
    (hdet : ∀ x y z, R x y → R x z → y = z) (origin : V) :
    ∀ (xs : List V) (start : V) (ys : List V),
      FirstReturn R origin start xs → FirstReturn R origin start ys →
      xs = ys := by
  intro xs
  induction xs with
  | nil =>
      intro start ys hx hy
      exact False.elim hx
  | cons x xs ih =>
      intro start ys hx hy
      cases ys with
      | nil => exact False.elim hy
      | cons y ys =>
          change R start x ∧ ((x = origin ∧ xs = []) ∨
            (x ≠ origin ∧ FirstReturn R origin x xs)) at hx
          change R start y ∧ ((y = origin ∧ ys = []) ∨
            (y ≠ origin ∧ FirstReturn R origin y ys)) at hy
          have he : x = y := hdet start x y hx.1 hy.1
          subst y
          rcases hx.2 with hstop | hnext
          · rcases hy.2 with hstop' | hnext'
            · rw [hstop.2, hstop'.2]
            · exact False.elim (hnext'.1 hstop.1)
          · rcases hy.2 with hstop' | hnext'
            · exact False.elim (hnext.1 hstop'.1)
            · have tails : xs = ys := ih x ys hnext.2 hnext'.2
              rw [tails]

/-- An oriented edge chosen from a flexible port at a good source.
The source restriction is necessary: three-turn vertices can have
several flexible outgoing edges. -/
def GoodStep {V : Type u} (adj flexible : V → V → Prop)
    (good : V → Prop) (x y : V) : Prop :=
  adj x y ∧ good x ∧ flexible x y

/-- Local uniqueness of the flexible port on good sources is exactly
the deterministic route hypothesis. -/
theorem good_step_deterministic {V : Type u}
    (adj flexible : V → V → Prop) (good : V → Prop)
    (hlocal : ∀ x y z, good x → adj x y → adj x z →
      flexible x y → flexible x z → y = z) :
    ∀ x y z, GoodStep adj flexible good x y →
      GoodStep adj flexible good x z → y = z := by
  intro x y z hy hz
  unfold GoodStep at hy hz
  exact hlocal x y z hy.2.1 hy.1 hz.1 hy.2.2 hz.2.2

/-- Once oriented selected cycles have been encoded by their finite
first returns, at most one such cycle can pass through a good vertex. -/
theorem good_cycles_route_unique {V : Type u}
    (adj flexible : V → V → Prop) (good : V → Prop)
    (hlocal : ∀ x y z, good x → adj x y → adj x z →
      flexible x y → flexible x z → y = z)
    (root : V) (xs ys : List V)
    (hx : FirstReturn (GoodStep adj flexible good) root root xs)
    (hy : FirstReturn (GoodStep adj flexible good) root root ys) :
    xs = ys :=
  first_return_unique (GoodStep adj flexible good)
    (good_step_deterministic adj flexible good hlocal) root xs root ys hx hy

#print axioms opposite_turn_pairs
#print axioms TurnTable.two_flexible_unique
#print axioms TurnTable.two_allowed_uses_flexible
#print axioms TurnTable.three_all_flexible
#print axioms first_return_unique
#print axioms good_step_deterministic
#print axioms good_cycles_route_unique

end NearGirthFiniteTurns
