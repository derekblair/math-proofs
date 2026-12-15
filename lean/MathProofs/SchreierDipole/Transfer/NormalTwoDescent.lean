import MathProofs.SchreierDipole.Transfer.ActualRightCosetLift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Push

/- Adapted from the PR 155 checkpoint NormalTwoDescent.lean. -/
namespace SchreierDipole.Transfer
namespace MetabelianSchreier
open FiberDyadicLaps TwoShoreAction
variable {G C : Type*} [Group G]

def ProperMarks (H : Subgroup G) (marks : C → G) : Prop :=
  ∀ a b (x : RC H), right H (marks a) x = right H (marks b) x → a=b

def Tape (H : Subgroup G) (marks : C → G) : Prop :=
  ∃ (cs : Nat → C) (r : G) (k : Nat),
    0 < k ∧ (k = 1 → cs 0 ≠ cs 1) ∧
    markedPrefix (fun c => matchPerm (rightPerm H (marks c))) cs (2^k)
      (Sum.inl (mk H r)) = Sum.inl (mk H r) ∧
    ∀ s t, s < 2^k → t < 2^k →
      markedPrefix (fun c => matchPerm (rightPerm H (marks c))) cs s (Sum.inl (mk H r)) =
      markedPrefix (fun c => matchPerm (rightPerm H (marks c))) cs t (Sum.inl (mk H r)) → s=t

def HasMarkedDyadic (H : Subgroup G) (marks : C → G) : Prop :=
  ∃ (cs : Nat → C) (K m : Nat), Cycle (CosetEdge H marks) cs (2^K) m

theorem proj_surjective (H B : Subgroup G) (h : H ≤ B) :
    Function.Surjective (proj H B h) := by
  intro z
  refine Quotient.inductionOn z ?_
  intro g
  exact ⟨mk H g,rfl⟩

theorem strict_shore_of_moved [Finite (RC H)] (N : Subgroup G) [N.Normal]
    (moves : ∃ (n : N) (x : RC H), right H (n:G) x ≠ x) :
    Nat.card (RC (H⊔N)) < Nat.card (RC H) := by
  classical
  let q := proj H (H⊔N) le_sup_left
  have surj : Function.Surjective q := proj_surjective H _ _
  have : Finite (RC (H⊔N)) := Finite.of_surjective _ surj
  obtain ⟨n,x,hn⟩ := moves
  have hni : ¬Function.Injective q := fun h =>
    hn (h (right_fiber_fixed H N n x))
  let := Fintype.ofFinite (RC H)
  let := Fintype.ofFinite (RC (H⊔N))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_surjective_not_injective q surj hni

theorem collapsed_tape (B : Subgroup G) (marks : C → G)
    (bad : ¬ProperMarks B marks) : Tape B marks := by
  classical
  unfold ProperMarks at bad
  push Not at bad
  obtain ⟨a,b,x,hx,hn⟩ := bad
  revert hx
  refine Quotient.inductionOn x ?_
  intro r hx
  change right B (marks a) (mk B r) = right B (marks b) (mk B r) at hx
  let cs : Nat → C := fun n => if n=0 then a else b
  refine ⟨cs,r,1,by decide,?_,?_,?_⟩
  · intro _
    simpa [cs] using hn
  · change Sum.inl (right B (marks b)⁻¹ (right B (marks a) (mk B r))) =
       (Sum.inl (mk B r) : RC B ⊕ RC B)
    rw [hx, right_right, mul_inv_cancel, right_one]
  · intro s t hs ht he
    have hs' : s=0 ∨ s=1 := by omega
    have ht' : t=0 ∨ t=1 := by omega
    rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl
    · rfl
    · cases he
    · cases he
    · rfl

theorem lift_tape [Finite (RC H)] (N : Subgroup G) [N.Normal]
    (hp : IsPGroup 2 N) (marks : C → G)
    (proper : ProperMarks H marks) (tape : Tape (H⊔N) marks) :
    HasMarkedDyadic H marks := by
  obtain ⟨cs,r,k,hk,hd,he,hi⟩ := tape
  obtain ⟨l,hl⟩ := right_coset_dyadic_lift H N hp marks cs r k hk proper hd he hi
  exact ⟨cs,k+l,2^k,hl⟩

end MetabelianSchreier
end SchreierDipole.Transfer
