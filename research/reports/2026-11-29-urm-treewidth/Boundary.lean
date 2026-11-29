import Mathlib.Logic.Relation

namespace URMBoundary
open Relation

variable {α : Type*}

def Two (R S : α → α → Prop) (a b : α) : Prop := R a b ∨ S a b

def Summary (B : α → Prop) (R S : α → α → Prop) (a b : α) : Prop :=
  B a ∧ B b ∧ (ReflTransGen R a b ∨ ReflTransGen S a b)

def Entry (R S : α → α → Prop) (x z : α) : Prop :=
  z = x ∨
    (∃ a, ReflTransGen R z a ∧ R a x) ∨
    (∃ a, ReflTransGen S z a ∧ S a x)

theorem extendEntry {B : α → Prop} {R S : α → α → Prop}
    (switchRS : ∀ {a b c}, R a b → S b c → B b)
    (switchSR : ∀ {a b c}, S a b → R b c → B b)
    {x a b : α} (h : ∃ z, B z ∧ ReflTransGen (Summary B R S) x z ∧ Entry R S a z)
    (step : Two R S a b) :
    ∃ z, B z ∧ ReflTransGen (Summary B R S) x z ∧ Entry R S b z := by
  rcases h with ⟨z, hz, hxz, hz'⟩
  rcases hz' with hza | hr | hs
  · subst z
    rcases step with hr | hs
    · exact ⟨a, hz, hxz, Or.inr (Or.inl ⟨a, .refl, hr⟩)⟩
    · exact ⟨a, hz, hxz, Or.inr (Or.inr ⟨a, .refl, hs⟩)⟩
  · obtain ⟨w, hzw, hwa⟩ := hr
    rcases step with hab | hab
    · exact ⟨z, hz, hxz, Or.inr (Or.inl ⟨a, hzw.tail hwa, hab⟩)⟩
    · have ha : B a := switchRS hwa hab
      exact ⟨a, ha, hxz.tail ⟨hz, ha, .inl (hzw.tail hwa)⟩,
        .inr (.inr ⟨a, .refl, hab⟩)⟩
  · obtain ⟨w, hzw, hwa⟩ := hs
    rcases step with hab | hab
    · have ha : B a := switchSR hwa hab
      exact ⟨a, ha, hxz.tail ⟨hz, ha, .inr (hzw.tail hwa)⟩,
        .inr (.inl ⟨a, .refl, hab⟩)⟩
    · exact ⟨z, hz, hxz, .inr (.inr ⟨a, hzw.tail hwa, hab⟩)⟩

theorem thresholdJoin {B : α → Prop} {R S : α → α → Prop}
    (switchRS : ∀ {a b c}, R a b → S b c → B b)
    (switchSR : ∀ {a b c}, S a b → R b c → B b)
    {x y : α} (hx : B x) (hy : B y) :
    ReflTransGen (Two R S) x y ↔ ReflTransGen (Summary B R S) x y := by
  constructor
  · intro h
    have hinv (v : α) (e : ReflTransGen (Two R S) x v) :
        ∃ z, B z ∧ ReflTransGen (Summary B R S) x z ∧ Entry R S v z := by
      induction e with
      | refl => exact ⟨x, hx, .refl, .inl rfl⟩
      | tail _ h ih => exact extendEntry @switchRS @switchSR ih h
    obtain ⟨z, hz, hxz, hze⟩ := hinv y h
    rcases hze with hzy | ⟨w, hw, hwy⟩ | ⟨w, hw, hwy⟩
    · rwa [hzy] at hxz
    · exact hxz.tail ⟨hz, hy, .inl (hw.tail hwy)⟩
    · exact hxz.tail ⟨hz, hy, .inr (hw.tail hwy)⟩
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hab ih =>
      obtain ⟨ha, _, hp⟩ := hab
      rcases hp with hp | hp
      · exact (ih ha).trans (ReflTransGen.mono (fun _ _ t => Or.inl t) _ _ hp)
      · exact (ih ha).trans (ReflTransGen.mono (fun _ _ t => Or.inr t) _ _ hp)

end URMBoundary
#print axioms URMBoundary.thresholdJoin
