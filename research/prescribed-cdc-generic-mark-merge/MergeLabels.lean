import ClosureBridge
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace MarkedTreeCut
open scoped BigOperators
universe u v w

variable {L : Type u} {M : Type v} {C : Type w}

def mergeLabels (π : L → M) : Branch L → Branch M
  | .leaf i => .leaf (π i)
  | .fork x y => .fork (mergeLabels π x) (mergeLabels π y)

theorem merge_realizes (π : L→M) (σ : M→Bool) (b : Branch L) (a : Bool) (k : Nat) :
    Realizes σ (mergeLabels π b) a k ↔ Realizes (σ ∘ π) b a k := by
  induction b generalizing a k with
  | leaf l =>
    constructor <;> intro h <;> cases h
    · exact .leaf l
    · exact .leaf (π l)
  | fork b c ib ic =>
    constructor
    · intro h
      cases h with
      | fork hb hc => exact Realizes.fork ((ib _ _).1 hb) ((ic _ _).1 hc) _
    · intro h
      cases h with
      | fork hb hc => exact Realizes.fork ((ib _ _).2 hb) ((ic _ _).2 hc) _

theorem merge_robust (π : L→M) (surj : Function.Surjective π) (x y : Branch L)
    (h : Robust x y) : Robust (mergeLabels π x) (mergeLabels π y) := by
  intro σ sep n hh
  obtain ⟨a,b,ab⟩ := sep
  obtain ⟨i,hi⟩ := surj a
  obtain ⟨j,hj⟩ := surj b
  have sep' : ∃ i j, (σ ∘ π) i ≠ (σ ∘ π) j :=
    ⟨i,j,by simpa [Function.comp_def,hi,hj] using ab⟩
  obtain ⟨s,t,k,l,rx,ry,hn⟩ := hh
  exact h _ sep' n ⟨s,t,k,l,(merge_realizes π σ x s k).1 rx,
    (merge_realizes π σ y t l).1 ry,hn⟩

variable [Fintype L] [DecidableEq L] [DecidableEq M] [AddCommGroup C]
def mergeFlux (π : L→M) (f : L→C) : M→C :=
  fun j => ∑ i, if π i=j then f i else 0

theorem mergeFlux_add (π : L→M) (f g : L→C) :
    mergeFlux π (f+g) = mergeFlux π f + mergeFlux π g := by
  funext j
  change (∑ i, if π i=j then f i+g i else 0) =
    (∑ i, if π i=j then f i else 0)+(∑ i, if π i=j then g i else 0)
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : π i=j <;> simp [h]

theorem mergeFlux_point (π : L→M) (i : L) (c : C) :
    mergeFlux π (pointFlux i c) = pointFlux (π i) c := by
  funext j
  unfold mergeFlux pointFlux
  calc
    (∑ a, if π a=j then (if a=i then c else 0) else 0) =
        ∑ a, if a=i then (if π i=j then c else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases e : a=i
      · subst a; simp
      · simp [e]
    _ = if j=π i then c else 0 := by
      rw [Finset.sum_eq_single i]
      · simp [eq_comm]
      · intro b _ hbi; simp [hbi]
      · simp

theorem flow_push (π : L→M) {b : Branch L} {s : C} {f : L→C} (h : Flow b s f) :
    Flow (mergeLabels π b) s (mergeFlux π f) := by
  induction h with
  | leaf i hn => rw [mergeFlux_point]; exact .leaf (π i) hn
  | fork hx hy hne ihx ihy => rw [mergeFlux_add]; exact .fork ihx ihy hne

theorem flow_pull (π : L→M) (b : Branch L) (s : C) (g : M→C)
    (h : Flow (mergeLabels π b) s g) :
    ∃ f, Flow b s f ∧ mergeFlux π f = g := by
  induction b generalizing s g with
  | leaf i =>
    obtain ⟨nz,eq⟩ := dp_complete h
    exact ⟨_, .leaf i nz,(mergeFlux_point π i s).trans eq.symm⟩
  | fork b c ib ic =>
    obtain ⟨nz,a,d,x,y,ss,gg,hx,hy⟩ := dp_complete h
    obtain ⟨u,hu,eu⟩ := ib a x (dp_sound hx)
    obtain ⟨v,hv,ev⟩ := ic d y (dp_sound hy)
    exact ⟨u+v, ss ▸ Flow.fork hu hv (ss.symm ▸ nz),
      (mergeFlux_add π u v).trans (by rw [eu,ev,gg])⟩

def PeriodClosed (π : L→M) (b : Branch L) : Prop :=
  ∀ (s : C) (f g : L→C), Flow b s f → mergeFlux π f=mergeFlux π g → Flow b s g

theorem merge_lift_zeroJoin (π : L→M) (htwo : ∀ c : C, c+c=0)
    (x y : Branch L) (hper : PeriodClosed (C := C) π x)
    (h : ZeroJoin (mergeLabels π x) (mergeLabels π y) C) : ZeroJoin x y C := by
  obtain ⟨s,h⟩ := h
  obtain ⟨w,wx,wy⟩ := (zero_glue_iff_common htwo _ _ s).mp h
  obtain ⟨a,ha,ea⟩ := flow_pull π x s w (dp_sound wx)
  obtain ⟨b,hb,eb⟩ := flow_pull π y s w (dp_sound wy)
  exact ⟨s,(zero_glue_iff_common htwo _ _ s).mpr
    ⟨b,dp_complete (hper s a b ha (ea.trans eb.symm)),dp_complete hb⟩⟩

theorem merge_period_contradiction (π : L→M) (htwo : ∀ c : C, c+c=0)
    (surj : Function.Surjective π)
    (small : ∀ x y : Branch M, Robust x y → ZeroJoin x y C)
    (x y : Branch L) (hper : PeriodClosed (C := C) π x) :
    ¬Obstruction x y C := by
  intro h
  exact h.2 (merge_lift_zeroJoin π htwo x y hper
    (small _ _ (merge_robust π surj x y h.1)))

#print axioms merge_lift_zeroJoin
#print axioms merge_period_contradiction
#print axioms merge_robust
#print axioms flow_push
#print axioms flow_pull
end MarkedTreeCut
