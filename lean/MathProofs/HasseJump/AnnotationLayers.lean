import MathProofs.HasseJump.AnnotationBase
import Mathlib.Data.Fintype.Powerset

/-! # Eliminating one vertex-set marker at a time

A layer retains the unmarked colour tests and the set of all inner states
obtained by marking an arbitrary subset. The union transition takes a
Cartesian product. Distinct markings with the same state count only once.
-/

namespace HasseJump.Clique.Verifier

variable {V W K L : Type} {F : Type → Type}

/-- The transitions act on states alone. The view is their specification. -/
structure Transitions (F : Type → Type) where
  view : {V K : Type} → Graph V K → F K
  merge : {K : Type} → F K → F K → F K
  update : {K L : Type} → (K → L) → (Bool → K → K → Prop) → F K → F L
  join_ok : ∀ {V W K : Type} (g : Graph V K) (h : Graph W K),
    view (g.join h) = merge (view g) (view h)
  rewrite_ok : ∀ {V K L : Type} (g : Graph V K) (f : K → L) (r : Bool → K → K → Prop),
    view (g.rewrite f r) = update f r (view g)

def tests : Transitions Base where
  view := base
  merge := mergeBase
  update := rewriteBase
  join_ok := base_join
  rewrite_ok := base_rewrite

abbrev Layer (F : Type → Type) (K : Type) := Base K × Set (F (K × Prop))

private theorem mark_join (g : Graph V K) (h : Graph W K) (p : V ⊕ W → Prop) :
    (g.join h).mark p = (g.mark (fun x => p (.inl x))).join (h.mark (fun y => p (.inr y))) := by
  have colors : (fun z => ((g.join h).color z,p z)) =
      Sum.elim (fun x => (g.color x,p (.inl x))) (fun y => (h.color y,p (.inr y))) := by
    funext z
    cases z <;> rfl
  have edges : (g.join h).edge =
      ((g.mark (fun x => p (.inl x))).join (h.mark (fun y => p (.inr y)))).edge := by
    funext b x y
    cases x <;> cases y <;> rfl
  exact congrArg₂ (@Graph.mk (V ⊕ W) (K × Prop)) colors edges

def extensions (a : Transitions F) (g : Graph V K) : Layer F K :=
  (base g,Set.range fun p : V → Prop => a.view (g.mark p))

def mergeLayer (a : Transitions F) (s t : Layer F K) : Layer F K :=
  (mergeBase s.1 t.1,{u | ∃ x ∈ s.2, ∃ y ∈ t.2, a.merge x y = u})

def updateLayer (a : Transitions F) (f : K → L) (r : Bool → K → K → Prop)
    (s : Layer F K) : Layer F L :=
  (rewriteBase f r s.1,{u | ∃ x ∈ s.2,
    a.update (fun i : K × Prop => (f i.1,i.2)) (fun b i j => r b i.1 j.1) x = u})

theorem extensions_join (a : Transitions F) (g : Graph V K) (h : Graph W K) :
    extensions a (g.join h) = mergeLayer a (extensions a g) (extensions a h) := by
  refine Prod.ext (base_join g h) ?_
  apply Set.ext
  intro u
  constructor
  · rintro ⟨p,rfl⟩
    have step := congrArg (fun z => a.view z) (mark_join g h p)
    exact ⟨_,⟨fun x => p (.inl x),rfl⟩,_,⟨fun y => p (.inr y),rfl⟩,
      (step.trans (a.join_ok _ _)).symm⟩
  · rintro ⟨x,⟨p,rfl⟩,y,⟨q,rfl⟩,rfl⟩
    have step := congrArg (fun z => a.view z) (mark_join g h (Sum.elim p q))
    exact ⟨Sum.elim p q,step.trans (a.join_ok _ _)⟩

theorem extensions_rewrite (a : Transitions F) (g : Graph V K) (f : K → L)
    (r : Bool → K → K → Prop) :
    extensions a (g.rewrite f r) = updateLayer a f r (extensions a g) := by
  refine Prod.ext (base_rewrite g f r) ?_
  apply Set.ext
  intro u
  have eq (p : V → Prop) : a.view ((g.rewrite f r).mark p) =
      a.update (fun i : K × Prop => (f i.1,i.2)) (fun b i j => r b i.1 j.1)
        (a.view (g.mark p)) :=
    a.rewrite_ok (g.mark p) (fun i => (f i.1,i.2)) (fun b i j => r b i.1 j.1)
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨_,⟨p,rfl⟩,(eq p).symm⟩
  · rintro ⟨x,⟨p,rfl⟩,rfl⟩
    exact ⟨p,eq p⟩

def Transitions.layer (a : Transitions F) : Transitions (Layer F) where
  view := extensions a
  merge := mergeLayer a
  update := updateLayer a
  join_ok := extensions_join a
  rewrite_ok := extensions_rewrite a

/-- Three singleton choices and a cut. No vertex type occurs in the state. -/
abbrev State (K : Type) := Layer (Layer (Layer (Layer Base))) K

def machine : Transitions State := tests.layer.layer.layer.layer

theorem finite_prop : Finite Prop := by
  classical
  apply Finite.of_injective (fun p : Prop => decide p)
  intro p q h
  apply propext
  simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp h

private theorem finite_base (K : Type) [Finite K] : Finite (Base K) := by
  classical
  let : Finite Prop := finite_prop
  let := Fintype.ofFinite K
  let := Fintype.ofFinite Prop
  infer_instance

private theorem finite_layer (F : Type → Type) (h : ∀ (K : Type) [Finite K], Finite (F K))
    (K : Type) [Finite K] : Finite (Layer F K) := by
  classical
  let : Finite Prop := finite_prop
  let : Finite (Base K) := finite_base K
  let := Fintype.ofFinite K
  let := Fintype.ofFinite Prop
  let : Finite (F (K × Prop)) := h _
  let := Fintype.ofFinite (Base K)
  let := Fintype.ofFinite (F (K × Prop))
  infer_instance

theorem finite_state (K : Type) [Finite K] : Finite (State K) :=
  finite_layer _ (finite_layer _ (finite_layer _ (finite_layer Base finite_base))) K

end HasseJump.Clique.Verifier
