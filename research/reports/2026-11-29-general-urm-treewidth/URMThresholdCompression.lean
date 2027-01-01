import Mathlib

namespace URMThresholdCompression

open Relation

variable {V W : Type*} [LinearOrder W]

/-- The base graph at a fixed threshold has one extra internal vertex
with exactly the two displayed incident edges passing their respective
threshold tests. The original graph is undirected when R is symmetric. -/
inductive OldThreshold (R : V → V → Prop) (t a b : W) (u v : V) :
    Option V → Option V → Prop
  | old {x y} : R x y → OldThreshold R t a b u v (some x) (some y)
  | enterU : t ≤ a → OldThreshold R t a b u v (some u) none
  | leaveU : t ≤ a → OldThreshold R t a b u v none (some u)
  | enterV : t ≤ b → OldThreshold R t a b u v (some v) none
  | leaveV : t ≤ b → OldThreshold R t a b u v none (some v)

/-- The virtual replacement edge has the weakest of the two capacities. -/
inductive NewThreshold (R : V → V → Prop) (t a b : W) (u v : V) :
    V → V → Prop
  | old {x y} : R x y → NewThreshold R t a b u v x y
  | forward : t ≤ min a b → NewThreshold R t a b u v u v
  | backward : t ≤ min a b → NewThreshold R t a b u v v u

theorem liftOldPath {A B : Type*} {r : A → A → Prop} {s : B → B → Prop}
    (f : A → B) (edge : ∀ {x y}, r x y → ReflTransGen s (f x) (f y))
    {x y} (path : ReflTransGen r x y) : ReflTransGen s (f x) (f y) := by
  induction path with
  | refl => exact .refl
  | tail _ e ih => exact ih.trans (edge e)

/-- Suppression preserves connectivity between all surviving vertices
at every capacity threshold, including if one or both old edges fail
the threshold. -/
theorem thresholdCompression (R : V → V → Prop) (t a b : W) (u v x y : V) :
    ReflTransGen (OldThreshold R t a b u v) (some x) (some y) ↔
      ReflTransGen (NewThreshold R t a b u v) x y := by
  constructor
  · intro h
    by_cases ha : t ≤ a
    · let f : Option V → V := fun z => z.getD u
      exact liftOldPath f (fun e => by
        cases e with
        | old hr => exact .single (.old hr)
        | enterU _ | leaveU _ => exact .refl
        | enterV hb => exact .single (.backward (le_min ha hb))
        | leaveV hb => exact .single (.forward (le_min ha hb))) h
    · let f : Option V → V := fun z => z.getD v
      exact liftOldPath f (fun e => by
        cases e with
        | old hr => exact .single (.old hr)
        | enterU h | leaveU h => exact False.elim (ha h)
        | enterV _ | leaveV _ => exact .refl) h
  · intro h
    apply liftOldPath some _ h
    intro x y e
    cases e with
    | old hr => exact .single (.old hr)
    | forward hab =>
      exact .tail (.single (.enterU (le_min_iff.mp hab).1)) (.leaveV (le_min_iff.mp hab).2)
    | backward hab =>
      exact .tail (.single (.enterV (le_min_iff.mp hab).2)) (.leaveU (le_min_iff.mp hab).1)

/-- An unordered edge inserted in a possibly already processed relation. -/
def insertRel (R : V → V → Prop) (e : V × V) (x y : V) : Prop :=
  R x y ∨ (x=e.1 ∧ y=e.2) ∨ (x=e.2 ∧ y=e.1)

theorem closureMono {A : Type*} {R S : A → A → Prop}
    (h : ∀ x y, R x y → S x y) {x y} (path : ReflTransGen R x y) :
    ReflTransGen S x y :=
  liftOldPath id (fun z => .single (h _ _ z)) path

def SymmetricRel (R : V → V → Prop) : Prop := ∀ {x y}, R x y → R y x

theorem closureSymmetric {R : V → V → Prop} (sym : SymmetricRel R) :
    SymmetricRel (ReflTransGen R) := by
  intro x y h
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact (ReflTransGen.single (sym e)).trans ih

theorem insertExisting {R : V → V → Prop} (sym : SymmetricRel R)
    (e : V × V) (linked : ReflTransGen R e.1 e.2) {x y} :
    ReflTransGen (insertRel R e) x y ↔ ReflTransGen R x y := by
  constructor
  · apply liftOldPath id
    intro a b he
    rcases he with h | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact .single h
    · subst a; subst b; exact linked
    · subst a; subst b; exact closureSymmetric sym linked
  · exact closureMono (fun _ _ h => Or.inl h)

theorem insertCongruent {R S : V → V → Prop}
    (h : ∀ x y, ReflTransGen R x y ↔ ReflTransGen S x y)
    (e : V × V) (x y : V) :
    ReflTransGen (insertRel R e) x y ↔ ReflTransGen (insertRel S e) x y := by
  have step {A B : V → V → Prop}
      (hAB : ∀ x y, ReflTransGen A x y → ReflTransGen B x y)
      {x y : V} (he : ReflTransGen (insertRel A e) x y) :
      ReflTransGen (insertRel B e) x y := by
    apply liftOldPath id _ he
    intro a b hab
    rcases hab with ha|ha
    · exact closureMono (fun _ _ h => Or.inl h) (hAB _ _ (.single ha))
    · exact .single (Or.inr ha)
  exact ⟨step (fun a b => (h a b).mp), step (fun a b => (h a b).mpr)⟩

/-- The list uses most-recent-first convention: its tail contains the
earlier edges in the fixed Kruskal order. -/
def history : List (V × V) → V → V → Prop
  | [] => fun _ _ => False
  | e::es => insertRel (history es) e

theorem historySymmetric (es : List (V × V)) : SymmetricRel (history es) := by
  induction es with
  | nil => intro x y h; exact h
  | cons e es ih =>
    intro x y h
    rcases h with h | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl (ih h)
    · exact Or.inr (Or.inr ⟨h2,h1⟩)
    · exact Or.inr (Or.inl ⟨h2,h1⟩)

noncomputable def chosen : List (V × V) → List (V × V)
  | [] => []
  | e::es => by
    classical
    exact if ReflTransGen (history (chosen es)) e.1 e.2 then chosen es else e::chosen es

theorem chosenConnectivity (es : List (V × V)) (x y : V) :
    ReflTransGen (history (chosen es)) x y ↔ ReflTransGen (history es) x y := by
  classical
  induction es generalizing x y with
  | nil => rfl
  | cons e es ih =>
    rw [chosen]
    by_cases h : ReflTransGen (history (chosen es)) e.1 e.2
    · rw [ite_eq_left h]
      change ReflTransGen (history (chosen es)) x y ↔
        ReflTransGen (insertRel (history es) e) x y
      exact (insertExisting (historySymmetric (chosen es)) e h).symm.trans
        (insertCongruent ih e x y)
    · rw [ite_eq_right h]
      exact insertCongruent ih e x y

/-- Flag for the NEW occurrence of an unordered edge, not membership in
the chosen list (which would conflate repeated edge occurrences). -/
noncomputable def accepts (earlier : List (V × V)) (e : V × V) : Bool := by
  classical
  exact if ReflTransGen (history (chosen earlier)) e.1 e.2 then false else true

/-- A Kruskal edge is retained precisely when its endpoints were not
connected by any earlier original edges, rather than merely the earlier
selected forest. This includes ties resolved by the fixed list order. -/
theorem accepts_iff (earlier : List (V × V)) (e : V × V) :
    accepts earlier e = true ↔ ¬ ReflTransGen (history earlier) e.1 e.2 := by
  classical
  unfold accepts
  rw [← chosenConnectivity earlier e.1 e.2]
  split_ifs <;> simp_all

end URMThresholdCompression

#print axioms URMThresholdCompression.thresholdCompression

#print axioms URMThresholdCompression.chosenConnectivity
#print axioms URMThresholdCompression.accepts_iff
