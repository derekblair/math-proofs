import TreedepthActualGadget

open scoped BigOperators

namespace TreedepthGadgetSize

open TreedepthActualGadget TreedepthCompressionForest

variable {V E : Type*} {r p s : ℕ}

/-- The exact finite leaf families used by the compressed reduction. -/
def leafTypes (V E : Type*) (r p s : ℕ) : LeafTypes V E r where
  stick _ := Fin (p-1)
  color _ := Fin (p-s-1)
  vertex _ := Fin (p-2)
  edge _ := Fin (p-2)

abbrev LeafCoordinates (V E : Type*) (r p s : ℕ) :=
  (Fin (r+2) × Fin (p-1)) ⊕ ((Fin r × Fin (p-s-1)) ⊕
  ((V × Fin r) ⊕ ((V × Fin (p-2)) ⊕
  ((E × Fin (p-2)) ⊕ (E × Fin r × Fin r)))))

def leafEquiv (V E : Type*) (r p s : ℕ) :
    Leaf (leafTypes V E r p s) ≃ LeafCoordinates V E r p s where
  toFun
    | .stick j a => .inl (j,a)
    | .color i a => .inr (.inl (i,a))
    | .lower v i => .inr (.inr (.inl (v,i)))
    | .vertex v a => .inr (.inr (.inr (.inl (v,a))))
    | .edge e a => .inr (.inr (.inr (.inr (.inl (e,a)))))
    | .pair e i j => .inr (.inr (.inr (.inr (.inr (e,i,j)))))
  invFun
    | .inl (j,a) => .stick j a
    | .inr (.inl (i,a)) => .color i a
    | .inr (.inr (.inl (v,i))) => .lower v i
    | .inr (.inr (.inr (.inl (v,a)))) => .vertex v a
    | .inr (.inr (.inr (.inr (.inl (e,a))))) => .edge e a
    | .inr (.inr (.inr (.inr (.inr (e,i,j))))) => .pair e i j
  left_inv := by intro a; cases a <;> rfl
  right_inv := by
    rintro (a | a | a | a | a | a) <;> rfl

variable [Fintype V] [Fintype E]

noncomputable instance finiteLeaves :
    Fintype (Leaf (leafTypes V E r p s)) :=
  Fintype.ofEquiv (LeafCoordinates V E r p s) (leafEquiv V E r p s).symm

noncomputable instance finiteNodes :
    Fintype (Node (leafTypes V E r p s)) :=
  inferInstanceAs (Fintype (Σ a : Core V E ⊕ Leaf (leafTypes V E r p s),
    Fin (Width (leafTypes V E r p s) a)))

theorem leafCard :
    Fintype.card (Leaf (leafTypes V E r p s)) =
      (r+2)*(p-1)+r*(p-s-1)+Fintype.card V*r+Fintype.card V*(p-2)+
        Fintype.card E*(p-2)+Fintype.card E*r*r := by
  rw [Fintype.card_congr (leafEquiv V E r p s)]
  simp [LeafCoordinates, Nat.mul_assoc]
  ring

theorem rawNodeCard :
    Fintype.card (Node (leafTypes V E r p s)) =
      2*r+4+Fintype.card V*r+Fintype.card V+Fintype.card E+
        Fintype.card (Leaf (leafTypes V E r p s)) := by
  change Fintype.card (Σ a : Core V E ⊕ Leaf (leafTypes V E r p s),
    Fin (Width (leafTypes V E r p s) a)) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Fintype.sum_sum_type]
  simp [Width, coreWidth, pendantWidth]
  ring

/-- Exact vertex count of the instantiated compressed Hasse graph. -/
theorem exactNodeCard (hp : 2 ≤ p) (hps : s+1 ≤ p) :
    Fintype.card (Node (leafTypes V E r p s)) =
      r+4+(r+2)*(p-1)+r*(p-s)+Fintype.card V*(p-1+2*r)+
        Fintype.card E*(p-1+r*r) := by
  rw [rawNodeCard, leafCard]
  have he : p-2+1 = p-1 := by omega
  have hs : p-s-1+1 = p-s := by omega
  calc
    _ = r+4+(r+2)*(p-1)+r*(p-s-1+1)+Fintype.card V*(p-2+1+2*r)+
          Fintype.card E*(p-2+1+r*r) := by ring
    _ = _ := by rw [he, hs]

theorem polynomialNodeBound (hp : 2 ≤ p) (hps : s+1 ≤ p) :
    Fintype.card (Node (leafTypes V E r p s)) ≤
      (2*r+2+Fintype.card V+Fintype.card E)*p+(r+4)+
      (2*r)*Fintype.card V+r*r*Fintype.card E := by
  rw [exactNodeCard hp hps]
  have h₁ := Nat.mul_le_mul_left (r+2) (Nat.sub_le p 1)
  have h₂ := Nat.mul_le_mul_left r (Nat.sub_le p s)
  have h₃ := Nat.mul_le_mul_left (Fintype.card V)
    (Nat.add_le_add_right (Nat.sub_le p 1) (2*r))
  have h₄ := Nat.mul_le_mul_left (Fintype.card E)
    (Nat.add_le_add_right (Nat.sub_le p 1) (r*r))
  calc
    _ ≤ r+4+(r+2)*p+r*p+Fintype.card V*(p+2*r)+Fintype.card E*(p+r*r) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl _) h₁) h₂) h₃) h₄
    _ = _ := by ring

end TreedepthGadgetSize

#print axioms TreedepthGadgetSize.leafCard
#print axioms TreedepthGadgetSize.exactNodeCard
#print axioms TreedepthGadgetSize.polynomialNodeBound
