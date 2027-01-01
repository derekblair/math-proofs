import MathProofs.DyadicRank.StoredNetSquareSplit

/-! Both left and right input mixtures are written before the recursive
batch. Each output mixture addresses one result in every child. -/
noncomputable section
namespace DyadicRank.StoredNet
open Tape (Formula)
open Rank48 (Ix splitIndex)
open StoredBuild (Small)
variable {X : Type}

abbrev Sides (X : Type) (m : ℕ) := Cell X m ⊕ Cell X m
abbrev Branch (X : Type) := X × Fin 48

def mixPort (b q m : ℕ) (f : Cell X (m+1) → Sides X (m+1)) (c : ℕ → Ix → ℤ)
    (z : Cell (Branch X) m) : Formula (Sides X (m+1)) :=
  mixture (q := q) b (finProdFinEquiv : Ix ≃ Fin 16) (fun a => c z.1.2.val a)
    (fun a => f (z.1.1,splitIndex m (a.1,z.2.1),splitIndex m (a.2,z.2.2)))

def preMix (X : Type) (b q m : ℕ) :
    Sides (Branch X) m → Formula (Sides X (m+1)) :=
  Sum.elim (mixPort b q m Sum.inl Rank48.left) (mixPort b q m Sum.inr Rank48.right)

def postMix (X : Type) (b q : ℕ) [Fact q.Prime] (m : ℕ)
    (z : Cell X (m+1)) : Formula (Cell (Branch X) m) :=
  let a := (splitIndex m).symm z.2.1
  let d := (splitIndex m).symm z.2.2
  mixture b (Equiv.refl (Fin 48)) (fun r => StoredFast.weight4 q r.val (a.1,d.1))
    (fun r => ((z.1,r),a.2,d.2))

def scalarMix (X : Type) (z : Cell X 0) : Formula (Sides X 0) :=
  .node true (.leaf (.inl z)) (.leaf (.inr z))

theorem preMix_size (b q m : ℕ) (z : Sides (Branch X) m) :
    Small (96*(b+1)) (preMix X b q m z) := by
  have h (f : Cell X (m+1) → Sides X (m+1)) (c : ℕ → Ix → ℤ)
      (a : Cell (Branch X) m) : Small (96*(b+1)) (mixPort b q m f c a) := by
    unfold mixPort
    have he : 1+16*(6*b+5) ≤ 96*(b+1) := by omega
    exact mixture_bound he _ _ _
  cases z with
  | inl a => exact h Sum.inl Rank48.left a
  | inr a => exact h Sum.inr Rank48.right a

theorem postMix_size (b q : ℕ) [Fact q.Prime] (m : ℕ) (z : Cell X (m+1)) :
    Small (288*(b+1)) (postMix X b q m z) := by
  unfold postMix
  dsimp only
  have he : 1+48*(6*b+5) ≤ 288*(b+1) := by omega
  exact mixture_bound he _ _ _

end DyadicRank.StoredNet
