import Std

namespace Typed
abbrev S (α : Type) := α → Prop
def union {α : Type} (s t : S α) : S α := fun x => s x ∨ t x
def sub {α : Type} (s t : S α) : Prop := ∀ x, s x → t x
def add {α : Type} (op : α → α → α) (s t : S α) : S α :=
  fun x => ∃ a b, s a ∧ t b ∧ op a b = x
def image {α β : Type} (h : α → β) (s : S α) : S β :=
  fun y => ∃ x, s x ∧ h x = y
def sat {α : Type} (op : α → α → α) (s : S α) (d : α) : S α :=
  union s (image (fun x => op x d) s)

theorem image_add {α β : Type} (op : α→α→α) (oq : β→β→β) (h : α→β)
  (law : ∀ a b, h (op a b) = oq (h a) (h b)) (s t : S α) :
  image h (add op s t) = add oq (image h s) (image h t) := by
  funext z; apply propext; constructor
  · rintro ⟨_, ⟨x,y,hx,hy,rfl⟩,rfl⟩
    exact ⟨h x,h y,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,(law x y).symm⟩
  · rintro ⟨_,_,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨op x y,⟨x,y,hx,hy,rfl⟩,law x y⟩

theorem saturation_add {α : Type} (op : α→α→α) (s t : S α) (d : α)
    (h₁ : ∀ a b, op (op a d) b = op (op a b) d)
    (h₂ : ∀ a b, op a (op b d) = op (op a b) d)
    (h₃ : ∀ a b, op (op a d) (op b d) = op a b) :
    sat op (add op s t) d = add op (sat op s d) (sat op t d) := by
  funext z; apply propext; constructor
  · rintro (⟨x,y,hx,hy,rfl⟩ | ⟨_,⟨x,y,hx,hy,rfl⟩,rfl⟩)
    · exact ⟨x,y,Or.inl hx,Or.inl hy,rfl⟩
    · exact ⟨op x d,y,Or.inr ⟨x,hx,rfl⟩,Or.inl hy,h₁ x y⟩
  · rintro ⟨_,_,hx,hy,rfl⟩
    rcases hx with (ha | ⟨x,ha,rfl⟩) <;> rcases hy with (hb | ⟨y,hb,rfl⟩)
    · exact Or.inl ⟨_,_,ha,hb,rfl⟩
    · exact Or.inr ⟨_,⟨_,_,ha,hb,rfl⟩,(h₂ _ _).symm⟩
    · exact Or.inr ⟨_,⟨_,_,ha,hb,rfl⟩,(h₁ _ _).symm⟩
    · exact Or.inl ⟨_,_,ha,hb,(h₃ _ _).symm⟩

theorem add_monotone {α : Type} (op : α→α→α) (s t u v : S α) :
    sub s u → sub t v → sub (add op s t) (add op u v) := by
  rintro hs ht _ ⟨x,y,hx,hy,rfl⟩
  exact ⟨x,y,hs x hx,ht y hy,rfl⟩

#print axioms image_add
#print axioms saturation_add
#print axioms add_monotone
end Typed
