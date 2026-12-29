import MathProofs.DyadicRank.StoredBuildBodySize

/-! Orders of ports are data. A product uses mixed-radix numbering
and a sum places the right input immediately after the left input. -/
namespace DyadicRank.StoredNet

class Layout (X : Type) where
  width : ℕ
  number : X ≃ Fin width

namespace Layout
variable {X Y : Type}

instance (n : ℕ) : Layout (Fin n) := ⟨n,Equiv.refl _⟩

instance : Layout Unit := ⟨1,⟨fun _ => 0,fun _ => (),fun _ => rfl,
  fun i => Subsingleton.elim _ i⟩⟩

instance : Layout Bool :=
  ⟨2,⟨(fun b => if b then 1 else 0),(fun i => decide (i.val = 1)),
    fun b => by cases b <;> rfl,fun i => by fin_cases i <;> rfl⟩⟩

instance [Layout X] [Layout Y] : Layout (X × Y) :=
  ⟨(@width X _) * (@width Y _),((number (X := X)).prodCongr (number (X := Y))).trans finProdFinEquiv⟩

instance [Layout X] [Layout Y] : Layout (X ⊕ Y) :=
  ⟨(@width X _) + (@width Y _),((number (X := X)).sumCongr (number (X := Y))).trans finSumFinEquiv⟩

end Layout
end DyadicRank.StoredNet
