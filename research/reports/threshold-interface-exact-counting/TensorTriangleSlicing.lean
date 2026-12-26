import Lean
namespace TensorTriangleSlicing

structure Slot (α β γ : Type) where
  x : α
  y : β
  z : γ

def withFixedY (v : α × γ) (y : β) : Slot α β γ :=
  ⟨v.1, y, v.2⟩

def withFixedX (v : β × γ) (x : α) : Slot α β γ :=
  ⟨x, v.1, v.2⟩

def withFixedZ (v : α × β) (z : γ) : Slot α β γ :=
  ⟨v.1, v.2, z⟩

theorem unfixY (s : Slot α β γ) : withFixedY (s.x, s.z) s.y = s := rfl
theorem unfixX (s : Slot α β γ) : withFixedX (s.y, s.z) s.x = s := rfl
theorem unfixZ (s : Slot α β γ) : withFixedZ (s.x, s.y) s.z = s := rfl

theorem reconstruct (l m r : Slot α β γ) :
    (withFixedY (l.x,l.z) l.y, withFixedX (m.y,m.z) m.x,
     withFixedZ (r.x,r.y) r.z) = (l,m,r) := rfl

theorem pairNormalForm (F : Bool → Bool → Int) (x y : Bool) :
    F x y = F x false + F false y - F false false +
      (if x && y then F true true - F true false - F false true + F false false else 0) := by
  cases x <;> cases y <;> simp <;> omega

def normalized (F : α → β → Int) (x0 : α) (y0 : β) (x : α) (y : β) : Int :=
  F x y - F x y0 - F x0 y + F x0 y0

theorem normalizedRow (F : α → β → Int) (x0 : α) (y0 y : β) :
    normalized F x0 y0 x0 y = 0 := by
  unfold normalized
  omega

theorem normalizedCol (F : α → β → Int) (x0 x : α) (y0 : β) :
    normalized F x0 y0 x y0 = 0 := by
  unfold normalized
  omega

theorem edgeRestores (F : α → β → Int) (x0 x : α) (y0 y : β) :
    F x y = F x y0 + F x0 y - F x0 y0 + normalized F x0 y0 x y := by
  unfold normalized
  omega

theorem paddedTriangle (p a b : Int) (ha : -p < 2*a) (hb : -p < 2*b) :
    ¬p+a+b<0 := by omega

#print axioms reconstruct
#print axioms pairNormalForm
#print axioms normalizedRow
#print axioms normalizedCol
#print axioms edgeRestores
#print axioms paddedTriangle

end TensorTriangleSlicing
