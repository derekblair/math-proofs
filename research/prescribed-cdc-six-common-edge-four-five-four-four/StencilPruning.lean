import Std

namespace StencilPruning

def incl {α : Type} (f g : α → Prop) : Prop :=
  ∀ a, f a → g a

theorem mandatory_point_prunes {α : Type}
    (family : List (α → Prop)) (m : α → Prop) (x : α)
    (mandatory : ∀ f ∈ family, f x) (missing : ¬m x) :
    ¬∃ f ∈ family, incl f m := by
  rintro ⟨f, hf, hi⟩
  exact missing (hi x (mandatory f hf))

theorem child_partition_complete {α : Type}
    (a b : List (α → Prop)) (m : α → Prop) :
    (∃ f ∈ a ++ b, incl f m) ↔ (∃ f ∈ a, incl f m) ∨ (∃ f ∈ b, incl f m) := by
  constructor
  · rintro ⟨f,hf,hm⟩
    rcases List.mem_append.mp hf with ha | hb
    · exact Or.inl ⟨f,ha,hm⟩
    · exact Or.inr ⟨f,hb,hm⟩
  · rintro (⟨f,ha,hm⟩ | ⟨f,hb,hm⟩)
    · exact ⟨f,List.mem_append.mpr (.inl ha),hm⟩
    · exact ⟨f,List.mem_append.mpr (.inr hb),hm⟩

theorem transported_inclusion {α : Type} (f g : α → Prop)
    (p q : α → α) (left : ∀ x, q (p x) = x) :
    incl (fun x => f (q x)) (fun x => g (q x)) ↔ incl f g := by
  constructor
  · intro h x hx
    have v : f x → g x := by simpa only [left] using h (p x)
    exact v hx
  · intro h x hx
    exact h (q x) hx

#print axioms mandatory_point_prunes
#print axioms child_partition_complete
#print axioms transported_inclusion
end StencilPruning
