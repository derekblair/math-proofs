import MathProofs.HasseJump.CliqueShape
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Dedup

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

variable [DecidableEq V] [DecidableEq A]

def used (xs : List V) (w : Term V A) :=
  ((xs.filter fun x => decide (x ∈ w.verts)).map w.color).dedup

theorem mem_used {xs : List V} (all : ∀ x, x ∈ xs) {w : Term V A} {x : V}
    (hx : x ∈ w.verts) : w.color x ∈ used xs w :=
  List.mem_dedup.mpr (List.mem_map.mpr
    ⟨x,List.mem_filter.mpr ⟨all x,decide_eq_true hx⟩,rfl⟩)

theorem used_length [Fintype A] (xs : List V) (w : Term V A) :
    (used xs w).length ≤ min xs.length (Fintype.card A) := by
  unfold used
  apply le_min
  · apply (List.dedup_sublist _).length_le.trans
    rw [List.length_map]
    exact List.length_filter_le _ _
  · rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
    exact Finset.card_le_univ _

def pass (xs : List V) (f : A → A) (w : Term V A) :=
  paints f (used xs w) w

theorem pass_nodes [Fintype A] (xs : List V) (f : A → A) (w : Term V A) :
    (pass xs f w).nodes ≤ w.nodes + min xs.length (Fintype.card A) :=
  (nodes_paints f (used xs w) w).trans (Nat.add_le_add_left (used_length xs w) _)

def route (xs : List V) (f : Bank A → A) (s : Bool) (w : Term V (Bank A)) :=
  pass xs (place s) (pass xs (stage f) w)

theorem route_nodes [Fintype A] (xs : List V) (f : Bank A → A) (s : Bool)
    (w : Term V (Bank A)) :
    (route xs f s w).nodes ≤ w.nodes + 2 * min xs.length (Fintype.card (Bank A)) := by
  apply (pass_nodes xs (place s) (pass xs (stage f) w)).trans
  have := pass_nodes xs (stage f) w
  omega

theorem route_cuts (xs : List V) (f : Bank A → A) (s : Bool) (w : Term V (Bank A)) :
    cuts (route xs f s w) = cuts w := by
  simp only [route,pass,cuts_paints]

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
    have hy : y ∈ w.verts ∧ w.color y = w.color x :=
      of_decide_eq_true (List.find?_some (p := fun z =>
        decide (z ∈ w.verts ∧ w.color z = w.color x)) e)
    exact same y hy.1 x hx hy.2

structure Moved (w u : Term V A) (f : A → A) : Prop where
  valid : u.Valid
  support : u.verts = w.verts
  colors : ∀ x ∈ w.verts, u.color x = f (w.color x)
  arcs : ∀ x y, u.edge true x y ↔ w.edge true x y

theorem pass_spec {xs : List V} (all : ∀ x, x ∈ xs) (f : A → A)
    (idem : ∀ i, f (f i) = f i) {w : Term V A} (ok : w.Valid) :
    Moved w (pass xs f w) f := by
  have h := paint_scan f idem (used xs w) w ok
  exact ⟨h.valid,h.support,fun x hx => (h.colors x).trans (ite_eq_left (mem_used all hx)),h.arcs⟩

theorem route_spec {xs : List V} (all : ∀ x, x ∈ xs)
    (f : Bank A → A) (s : Bool) {w : Term V (Bank A)} (ok : w.Valid) :
    Moved w (route xs f s w) (fun a => place s (stage f a)) := by
  have a := pass_spec all _ (stage_idem f) ok
  have b := pass_spec all (place s) (fun _ => rfl) a.valid
  refine ⟨b.valid,b.support.trans a.support,?_,fun x y => (b.arcs x y).trans (a.arcs x y)⟩
  intro x hx
  exact (b.colors x (by rw [a.support]; exact hx)).trans (congrArg (place s) (a.colors x hx))

theorem route_color {xs : List V} (all : ∀ x, x ∈ xs) (s : Bool)
    {w : Term V (Bank A)} (ok : w.Valid) {name : V → A}
    (same : ∀ x ∈ w.verts, ∀ y ∈ w.verts, w.color x = w.color y → name x = name y)
    {x : V} (hx : x ∈ w.verts) (live : (w.color x).1 ≠ none) :
    (route xs (lookup xs w name) s w).color x = (some s,name x) := by
  rw [(route_spec all (lookup xs w name) s ok).colors x hx]
  unfold stage
  cases e : (w.color x).1 with
  | none => exact (live e).elim
  | some b =>
    change (some s,lookup xs w name (w.color x)) = _
    rw [lookup_eq all same hx]

end HasseJump.Clique.Dag
