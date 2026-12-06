import Std
namespace Neighborhood
variable {α : Type}
def Good (R : α → α → Prop) (S : α → Prop) : Prop :=
  ∃ x y, S x ∧ S y ∧ R x y
def Neigh (R : α → α → Prop) (S : α → Prop) (y : α) : Prop :=
  ∃ x, S x ∧ R x y

theorem union_success (R : α → α → Prop) (sym : ∀ x y, R x y → R y x)
    (S U : α → Prop) (h : ¬ Good R S) :
    Good R (fun x => S x ∨ U x) ↔
      (Good R U ∨ ∃ y, U y ∧ Neigh R S y) := by
  constructor
  · rintro ⟨x,y,hx,hy,e⟩
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact False.elim (h ⟨x,y,hx,hy,e⟩)
    · exact Or.inr ⟨y,hy,x,hx,e⟩
    · exact Or.inr ⟨x,hx,y,hy,sym x y e⟩
    · exact Or.inl ⟨x,y,hx,hy,e⟩
  · rintro (⟨x,y,hx,hy,e⟩|⟨y,hy,x,hx,e⟩)
    · exact ⟨x,y,Or.inr hx,Or.inr hy,e⟩
    · exact ⟨x,y,Or.inl hx,Or.inr hy,e⟩

theorem dominates (R : α → α → Prop) (sym : ∀ x y, R x y → R y x)
    (S T U : α → Prop) (hs : ¬Good R S) (ht : ¬Good R T)
    (h : ∀ y, Neigh R S y → Neigh R T y) :
    Good R (fun x => S x ∨ U x) → Good R (fun x => T x ∨ U x) := by
  intro g
  rcases (union_success R sym S U hs).1 g with a|⟨y,hy,z⟩
  · exact (union_success R sym T U ht).2 (Or.inl a)
  · exact (union_success R sym T U ht).2 (Or.inr ⟨y,hy,h y z⟩)

#print axioms union_success
#print axioms dominates
end Neighborhood
