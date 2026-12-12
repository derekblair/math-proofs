
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup

namespace PetersenTerminal

variable {A : Type*}

def middle (r : A → A → Prop) : List (A×A) → Prop
  | a::b::rest => r a.2 b.1 ∧ middle r (b::rest)
  | _ => True

private theorem middle_congr {R S : A → A → Prop} (b : A) (pairs : List (A×A))
    (apart : ∀ a∈pairs.dropLast, a.2≠b)
    (same : ∀ x≠b, ∀ y, R x y ↔ S x y) : middle R pairs ↔ middle S pairs := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
    cases rest with
    | nil => rfl
    | cons q tail =>
      have desc : ∀ a ∈ (q::tail).dropLast, a.2≠b := by
        intro a ha
        exact apart a (by simpa [List.dropLast_cons_cons] using List.mem_cons_of_mem p ha)
      have current : p.2≠b := apart p (by simp [List.dropLast_cons_cons])
      exact (same p.2 current q.1).and (ih desc)

def common (M : A → A → Prop) (P : A → Prop) (a b : A) (pairs : List (A×A)) : Prop :=
  pairs.head?.map Prod.fst=some a ∧ pairs.getLast?.map Prod.snd=some b ∧
  (pairs.flatMap (fun e => [e.1,e.2])).Nodup ∧
  (∀ x, x∈pairs.flatMap (fun e => [e.1,e.2]) ↔ P x) ∧
  ∀ e∈pairs, M e.1 e.2

def openRoute (M : A → A → Prop) (E : Sum Bool A → Sum Bool A → Prop) (P : A → Prop)
    (a b : A) (pairs : List (A×A)) : Prop :=
  common M P a b pairs ∧ E (.inl false) (.inr a) ∧ E (.inr b) (.inl true) ∧
    middle (fun i j => E (.inr i) (.inr j)) pairs

def closedAt (M F : A → A → Prop) (P : A → Prop) (a b : A)
    (pairs : List (A×A)) : Prop :=
  common M P a b pairs ∧ F b a ∧ middle F pairs

private theorem distinct_from_exit {M : A → A → Prop} {P : A → Prop} {a b : A}
    {pairs : List (A×A)} (c : common M P a b pairs) :
    ∀ e∈pairs.dropLast, e.2≠b := by
  intro e em
  cases last : pairs.getLast? with
  | none =>
    have h := c.2.1
    rw [last] at h
    contradiction
  | some z =>
    have zb : z.2=b := by
      have h := c.2.1
      rw [last] at h
      simpa using h
    have cut : pairs.dropLast++[z]=pairs :=
      List.dropLast_append_getLast? z (by simp [last])
    have h := c.2.2.1
    rw [←cut,List.flatMap_append,List.nodup_append] at h
    have left : e.2∈pairs.dropLast.flatMap (fun e => [e.1,e.2]) :=
      List.mem_flatMap.mpr ⟨e,em,by simp⟩
    have right : z.2∈[z].flatMap (fun e => [e.1,e.2]) := by simp
    intro eq
    exact h.2.2 _ left _ right (eq.trans zb.symm)

/-- A route spanning the port set with two terminal edges is equivalent to
the closed alternating route cut at its specified exterior edge. Interior
edge copies and exterior edge copies are kept distinct even for two ports. -/
theorem terminal_contraction {M F : A → A → Prop} {E : Sum Bool A → Sum Bool A → Prop}
    {P : A → Prop} (a b : A)
    (entry : E (.inl false) (.inr a)) (exit : E (.inr b) (.inl true))
    (new : F b a) (agree : ∀ x≠b, ∀ y, E (.inr x) (.inr y) ↔ F x y)
    (pairs : List (A×A)) :
    openRoute M E P a b pairs ↔ closedAt M F P a b pairs := by
  constructor
  · rintro ⟨h,_,_,r⟩
    exact ⟨h,new,(middle_congr b pairs (distinct_from_exit h) agree).mp r⟩
  · rintro ⟨h,_,r⟩
    exact ⟨h,entry,exit,(middle_congr b pairs (distinct_from_exit h) agree).mpr r⟩

#print axioms terminal_contraction
end PetersenTerminal
