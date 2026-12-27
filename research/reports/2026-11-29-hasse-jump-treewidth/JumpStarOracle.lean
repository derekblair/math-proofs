import MathProofs.HasseJump.AnchorTransport
import MathProofs.HasseStarForest.OracleResidue

/-! # Joint check with PR #194 at 69bc78a14908

This file needs both projects on the import path. The four constructors
of the companion oracle give the two sorts of owners and their children.
-/

namespace JumpStar
open HasseJump HasseJump.AnchorOrder HasseStarForest
open IntervalStarHasse IntervalStarOracleSize

variable {K : ℕ} {E : Type} [Fintype E] (F : Family K E) (p T : ℕ)

theorem samePad (j : ℕ) :
    IntervalStarConstruction.pad p T (IntervalStarOracleSize.beta F.dst F.d) j =
      F.pad p T j := by
  cases j <;> rfl

private noncomputable def dummy (i : Fin K) :
    dummyLeaves p T F.dst F.d i ≃ Fin (F.children p T (.inl i)) :=
  finCongr (congrArg Int.toNat (samePad F p T i.val))

noncomputable def rename : Oracle p T F.dst F.d ≃ F.Label p T where
  toFun
    | .anchor i => .inl (.inl i)
    | .root e => .inl (.inr e)
    | .pred e l => .inr ⟨.inr e,l⟩
    | .dummy i l => .inr ⟨.inl i,dummy F p T i l⟩
  invFun
    | .inl (.inl i) => .anchor i
    | .inl (.inr e) => .root e
    | .inr ⟨.inr e,l⟩ => .pred e l
    | .inr ⟨.inl i,l⟩ => .dummy i ((dummy F p T i).symm l)
  left_inv := by
    intro x
    cases x with
    | dummy i l => exact congrArg (IntervalStarHasse.Node.dummy i) ((dummy F p T i).symm_apply_apply l)
    | _ => rfl
  right_inv := by
    rintro ((i|e)|⟨(i|e),l⟩)
    · rfl
    · rfl
    · exact congrArg (fun x => (Sum.inr ⟨Sum.inl i,x⟩ : F.Label p T))
        ((dummy F p T i).apply_symm_apply l)
    · rfl

theorem rename_generator (x y : Oracle p T F.dst F.d) :
    Generator F.src F.dst x y ↔ F.generator p T (rename F p T x) (rename F p T y) := by
  constructor
  · intro h
    cases h with
    | exits e j hj => exact hj
    | _ => rfl
  · intro h
    cases x with
    | anchor i =>
      cases y with
      | anchor j =>
        change i.val + 1 = j.val at h
        have lt : i.val + 1 < K := by rw [h]; exact j.isLt
        have ej : (⟨i.val+1,lt⟩ : Fin K) = j := Fin.ext h
        rw [← ej]
        exact .anchorNext i.val lt
      | root e =>
        change F.src e = i at h
        subst i
        exact .enters e
      | _ => exact False.elim h
    | root e =>
      cases y with
      | anchor j => exact .exits e j h
      | _ => exact False.elim h
    | pred e l =>
      cases y with
      | anchor i => exact False.elim (Sum.inr_ne_inl h)
      | root f =>
        have ef : e = f := Sum.inr.inj h
        subst f
        exact .ownPred e l
      | _ => exact False.elim h
    | dummy i l =>
      cases y with
      | anchor j =>
        have ij : i = j := Sum.inl.inj h
        subst j
        exact .dummyIn i l
      | root e => exact False.elim (Sum.inl_ne_inr h)
      | _ => exact False.elim h

variable {m : ℕ} (r : E ≃ Fin m)

theorem query_size :
    (F.lifted r p T).val.1.code.N = 2 * Fintype.card (Oracle p T F.dst F.d) :=
  (F.lifted_size r p T).trans (congrArg (2 * ·) (Fintype.card_congr (rename F p T)).symm)

theorem query_count (h : F.Forward) :
    Modulator.countTarget (F.lifted r p T) =
      OracleResidue.extensionCount F.src F.dst F.d T p :=
  (F.lifted_count r p T h).trans
    (Nat.card_congr (numberingsEquiv (rename F p T) (rename_generator F p T)).symm)

#check query_count
#print axioms samePad
#print axioms rename
#print axioms rename_generator
#print axioms query_size
#print axioms query_count

end JumpStar
