import MathProofs.HasseJump.CliqueShape

/-! # Routing two child palettes through a spare palette

A parent can rename classes by an arbitrary map, including a permutation.
Move both child banks to the spare bank under the new names, then move
the spare bank to the requested destination. Each pass is idempotent.
-/

namespace HasseJump.Clique.Dag
open Term

abbrev Bank (A : Type) := Option Bool × A

variable {V A : Type}

def stage (f : Bank A → A) (a : Bank A) : Bank A :=
  match a.1 with
  | none => a
  | some _ => (none, f a)

def place (s : Bool) (a : Bank A) : Bank A := (some s, a.2)

private theorem stage_idem (f : Bank A → A) (a : Bank A) :
    stage f (stage f a) = stage f a := by
  rcases a with ⟨b,i⟩
  cases b <;> rfl

variable [DecidableEq A]

def route (ks : List (Bank A)) (f : Bank A → A) (s : Bool) (w : Term V (Bank A)) :=
  paints (place s) ks (paints (stage f) ks w)

theorem route_nodes (ks : List (Bank A)) (f : Bank A → A) (s : Bool) (w : Term V (Bank A)) :
    (route ks f s w).nodes ≤ w.nodes + 2 * ks.length := by
  apply (nodes_paints (place s) ks (paints (stage f) ks w)).trans
  have := nodes_paints (stage f) ks w
  omega

theorem route_cuts (ks : List (Bank A)) (f : Bank A → A) (s : Bool) (w : Term V (Bank A)) :
    cuts (route ks f s w) = cuts w := by
  rw [route,cuts_paints,cuts_paints]

variable [DecidableEq V]

/-- The first vertex of the old colour supplies its new name. No
representative is needed for an unused colour. -/
def lookup (xs : List V) (w : Term V (Bank A)) (name : V → A) (a : Bank A) : A :=
  match xs.find? (fun x => decide (x ∈ w.verts ∧ w.color x = a)) with
  | none => a.2
  | some x => name x

theorem lookup_eq {xs : List V} (all : ∀ x, x ∈ xs) {w : Term V (Bank A)} {name : V → A}
    (same : ∀ x ∈ w.verts, ∀ y ∈ w.verts, w.color x = w.color y → name x = name y)
    {x : V} (hx : x ∈ w.verts) :
    lookup xs w name (w.color x) = name x := by
  unfold lookup
  cases e : List.find? _ _ with
  | none =>
    exfalso
    apply List.find?_eq_none.mp e x (all x)
    exact decide_eq_true ⟨hx,rfl⟩
  | some y =>
    have hy := of_decide_eq_true (List.find?_some e)
    exact same y hy.1 x hx hy.2

theorem route_spec {ks : List (Bank A)} (all : ∀ a, a ∈ ks)
    (f : Bank A → A) (s : Bool) {w : Term V (Bank A)} (ok : w.Valid) :
    Repaint w (route ks f s w) (fun a => place s (stage f a)) := by
  have a := paints_spec _ (stage_idem f) ks all w ok
  have b := paints_spec (place s) (fun _ => rfl) ks all _ a.valid
  exact ⟨b.valid,b.support.trans a.support,
    fun x => (b.colors x).trans (congrArg (place s) (a.colors x)),
    fun x y => (b.arcs x y).trans (a.arcs x y)⟩

theorem route_color {xs : List V} (total : ∀ x, x ∈ xs)
    {ks : List (Bank A)} (all : ∀ a, a ∈ ks) (s : Bool)
    {w : Term V (Bank A)} (ok : w.Valid) {name : V → A}
    (same : ∀ x ∈ w.verts, ∀ y ∈ w.verts, w.color x = w.color y → name x = name y)
    {x : V} (hx : x ∈ w.verts) (live : (w.color x).1 ≠ none) :
    (route ks (lookup xs w name) s w).color x = (some s,name x) := by
  rw [(route_spec all (lookup xs w name) s ok).colors]
  unfold stage
  cases e : (w.color x).1 with
  | none => exact (live e).elim
  | some b =>
    change (some s,lookup xs w name (w.color x)) = _
    rw [lookup_eq total same hx]

end HasseJump.Clique.Dag
