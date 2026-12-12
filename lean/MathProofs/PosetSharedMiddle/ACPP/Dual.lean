import MathProofs.PosetSharedMiddle.ACPP.Defs
import MathProofs.PosetSharedMiddle.ACPP.Swap

/-!
# Passing to the dual poset

ACPP v2, §2.1, splits BFT triples into Cases A–D "passing to the dual poset and reversing the
order of the triple if necessary". Reversing a linear extension of `P` gives a linear
extension of the dual poset `Pᵒᵈ` (`LinExt.toDualExt`), so every comparison probability of
`Pᵒᵈ` is a reversed comparison probability of `P` (`prob_dual_before`), heights become
`h*(x) = n + 1 - h(x)` (`height_toDual`), and a BFT triple `(x, y, z)` of `P` gives the BFT
triple `(z, y, x)` of `Pᵒᵈ` (`isBFTTriple_toDual`).
-/

namespace PosetSharedMiddle

open OrderDual

universe u

section Transfer

variable {α β : Type*} [PartialOrder α] [Fintype α] [PartialOrder β] [Fintype β]

/-- Equivalent sets of linear extensions carry the same probabilities. -/
theorem prob_congr_linExtEquiv (e : LinExt α ≃ LinExt β) (E : LinExt β → Prop) :
    prob E = prob fun L : LinExt α => E (e L) := by
  unfold prob
  rw [Nat.card_congr (e.subtypeEquiv fun L => Iff.rfl).symm, Nat.card_congr e.symm]

/-- Equivalent sets of linear extensions carry the same expectations. -/
theorem expect_congr_linExtEquiv (e : LinExt α ≃ LinExt β) (g : LinExt β → ℝ) :
    expect g = expect fun L : LinExt α => g (e L) := by
  unfold expect
  rw [← Equiv.sum_comp e g, Nat.card_congr e.symm]

end Transfer

variable {α : Type u} [PartialOrder α] [Fintype α]

/-- The reverse of a linear extension of `α`, a linear extension of the dual order. -/
def LinExt.toDualExt (L : LinExt α) : LinExt αᵒᵈ :=
  ⟨ofDual.trans (L.1.trans Fin.revPerm), fun a b hab => by
    show Fin.rev (L.1 (ofDual a)) < Fin.rev (L.1 (ofDual b))
    rw [Fin.rev_lt_rev]
    exact L.2 (ofDual_lt_ofDual.mpr hab)⟩

/-- The reverse of a linear extension of the dual order, a linear extension of `α`. -/
def LinExt.ofDualExt (M : LinExt αᵒᵈ) : LinExt α :=
  ⟨toDual.trans (M.1.trans Fin.revPerm), fun a b hab => by
    show Fin.rev (M.1 (toDual a)) < Fin.rev (M.1 (toDual b))
    rw [Fin.rev_lt_rev]
    exact M.2 (toDual_lt_toDual.mpr hab)⟩

theorem LinExt.toDualExt_val (L : LinExt α) (x : α) :
    (L.toDualExt.1 (toDual x) : ℕ) = Fintype.card α - (L.1 x + 1) :=
  Fin.val_rev _

/-- Reversal is a bijection between the linear extensions of `α` and of `αᵒᵈ`. -/
def linExtDualEquiv : LinExt α ≃ LinExt αᵒᵈ where
  toFun := LinExt.toDualExt
  invFun := LinExt.ofDualExt
  left_inv L := LinExt.ext fun w => Fin.rev_rev (L.1 w)
  right_inv M := LinExt.ext fun w => Fin.rev_rev (M.1 w)

theorem LinExt.toDualExt_before (L : LinExt α) {x y : α} :
    L.toDualExt.Before (toDual x) (toDual y) ↔ L.Before y x :=
  Fin.rev_lt_rev

/-- Comparison probabilities of the dual poset are reversed comparison probabilities. -/
theorem prob_dual_before (x y : α) :
    (prob fun M : LinExt αᵒᵈ => M.Before (toDual x) (toDual y)) =
      prob fun L : LinExt α => L.Before y x := by
  rw [prob_congr_linExtEquiv linExtDualEquiv]
  exact prob_congr fun L => L.toDualExt_before

/-- Heights in the dual poset: `h*(x) = n + 1 - h(x)`. -/
theorem height_toDual (x : α) :
    height (toDual x) = Fintype.card α + 1 - height x := by
  unfold height
  rw [expect_congr_linExtEquiv linExtDualEquiv]
  have hfun : (fun L : LinExt α => ((linExtDualEquiv L).1 (toDual x) : ℕ) + (1 : ℝ)) =
      fun L => (Fintype.card α : ℝ) - (((L.1 x : ℕ) : ℝ) + 1) + 1 := by
    funext L
    have h1 : ((linExtDualEquiv L).1 (toDual x) : ℕ) = Fintype.card α - (L.1 x + 1) :=
      L.toDualExt_val x
    have h2 : (L.1 x : ℕ) + 1 ≤ Fintype.card α := (L.1 x).isLt
    rw [h1, Nat.cast_sub h2]
    push_cast
    ring
  rw [hfun, expect_add, expect_sub, expect_const, expect_const]
  ring

omit [Fintype α] in
theorem incomp_toDual {x y : α} : Incomp (toDual x) (toDual y) ↔ Incomp x y :=
  ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- A BFT triple `(x, y, z)` of `α` gives the BFT triple `(z, y, x)` of `αᵒᵈ`. -/
theorem isBFTTriple_toDual {x y z : α} (h : IsBFTTriple x y z) :
    IsBFTTriple (toDual z) (toDual y) (toDual x) := by
  obtain ⟨hxy, hxz, hyz, hnc, h1, h2, h3⟩ := h
  refine ⟨fun e => hyz (toDual.injective e).symm, fun e => hxz (toDual.injective e).symm,
    fun e => hxy (toDual.injective e).symm, fun ⟨a, b, c⟩ => hnc ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact fun hi => c (incomp_toDual.2 hi.symm)
  · exact fun hi => b (incomp_toDual.2 hi.symm)
  · exact fun hi => a (incomp_toDual.2 hi.symm)
  · rw [height_toDual, height_toDual]
    linarith
  · rw [height_toDual, height_toDual]
    linarith
  · rw [height_toDual, height_toDual]
    linarith

end PosetSharedMiddle
