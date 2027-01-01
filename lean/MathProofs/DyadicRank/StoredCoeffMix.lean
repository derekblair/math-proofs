import MathProofs.DyadicRank.StoredCoeffDigits

/-! Both orientations of the recursive square. Each occurrence reads
its own biased digit and produces the exact typed copy operand. -/
noncomputable section
namespace DyadicRank.StoredCoeff
open Rank48 (Ix splitIndex)
open StoredNet (Cell Branch Sides preMix postMix)
variable {X : Type} {q b m : ℕ}

def port (b m : ℕ) (f : Cell X (m+1) → Sides X (m+1)) (w : ℕ → Ix → ℕ × ℕ)
    (z : Cell (Branch X) m) : Packet (Sides X (m+1)) :=
  row b (finProdFinEquiv : Ix ≃ Fin 16) (w z.1.2.val)
    (fun a => f (z.1.1,splitIndex m (a.1,z.2.1),splitIndex m (a.2,z.2.2)))

def before (b q m : ℕ) : Sides (Branch X) m → Packet (Sides X (m+1)) :=
  Sum.elim (port b m Sum.inl (lhs b q)) (port b m Sum.inr (rhs b q))

def after (b q m : ℕ) (z : Cell X (m+1)) : Packet (Cell (Branch X) m) :=
  let a := (splitIndex m).symm z.2.1
  let d := (splitIndex m).symm z.2.2
  row b (Equiv.refl (Fin 48)) (fun r => out b q r.val (a.1,d.1))
    (fun r => ((z.1,r),a.2,d.2))

variable [Fact q.Prime]

theorem before_spec (hq : q ≤ 2^b) (z : Sides (Branch X) m) :
    Matches (before b q m z) (preMix X b q m z) := by
  cases z with
  | inl a =>
    change Matches (port b m Sum.inl (lhs b q) a) (StoredNet.mixPort b q m Sum.inl Rank48.left a)
    unfold port StoredNet.mixPort
    apply row_spec
    intro i
    rw [lhs_spec hq]
    exact ⟨rfl,by omega⟩
  | inr a =>
    change Matches (port b m Sum.inr (rhs b q) a) (StoredNet.mixPort b q m Sum.inr Rank48.right a)
    unfold port StoredNet.mixPort
    apply row_spec
    intro i
    rw [rhs_spec hq]
    exact ⟨rfl,by omega⟩

theorem after_spec (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (z : Cell X (m+1)) :
    Matches (after b q m z) (postMix X b q m z) := by
  unfold after postMix
  dsimp only
  apply row_spec
  intro i
  rw [out_spec hq ho]
  exact ⟨rfl,le_rfl⟩

end DyadicRank.StoredCoeff
