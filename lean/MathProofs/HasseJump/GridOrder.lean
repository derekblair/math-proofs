import MathProofs.HasseJump.GridBoard
import MathProofs.HasseJump.GridScoreBound
import MathProofs.HasseJump.GridPalette
import MathProofs.HasseJump.ExpressionHasse

/-! # A height-two order independent of the source edges -/

namespace HasseJump.Clique.Grid
open HasseTreedepth Param

def total (k n : ℕ) := blocks k * (n+1) * 2
abbrev Site (k n : ℕ) := Fin (total k n)

def bank (n a : ℕ) := a / 2 / (n+1)
def digit (n a : ℕ) := a / 2 % (n+1)
def upper (a : ℕ) := decide (a % 2 = 1)

variable {k n : ℕ}

def block (a : Site k n) : Block k :=
  ⟨bank n a,(Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr
    ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr a.isLt)⟩

def val (a : Site k n) : Fin (n+1) := ⟨digit n a,Nat.mod_lt _ (Nat.succ_pos _)⟩
def side (a : Site k n) := upper a.val

theorem onto (i : Block k) (x : Fin (n+1)) (d : Bool) :
    ∃ a : Site k n, block a = i ∧ val a = x ∧ side a = d := by
  let j : Fin 2 := bif d then 1 else 0
  refine ⟨pack (pack i x) j,Fin.ext ?_,Fin.ext ?_,?_⟩
  · change bank n (pack (pack i x) j) = i.val
    rw [bank,(unpack _ _).1,(unpack _ _).1]
  · change digit n (pack (pack i x) j) = x.val
    rw [digit,(unpack _ _).1,(unpack _ _).2]
  · change upper (pack (pack i x) j).val = d
    rw [upper,(unpack _ _).2]
    cases d <;> rfl

theorem joint (a c : Site k n) (b : block a = block c) (v : val a = val c)
    (s : side a = side c) : a = c := by
  have e : a.val / 2 / (n+1) = c.val / 2 / (n+1) := congrArg Fin.val b
  have m : a.val / 2 % (n+1) = c.val / 2 % (n+1) := congrArg Fin.val v
  have t := Nat.mod_add_div (a.val / 2) (n+1)
  rw [e,m,Nat.mod_add_div] at t
  have low : a.val % 2 = 1 ↔ c.val % 2 = 1 := by
    simpa only [side,upper,decide_eq_true_eq] using Bool.eq_iff_iff.mp s
  exact Fin.ext (by omega)

def nextBit (k i j : ℕ) :=
  decide (stage k i + 1 = stage k j) && decide (coord k i true = coord k j false)

def wireBit (k n a c : ℕ) :=
  !upper a && upper c &&
    (decide (bank n a = bank n c) || nextBit k (bank n a) (bank n c) ||
      (nextBit k (bank n c) (bank n a) && !decide (digit n a = digit n c)))

theorem wire_iff (a c : Site k n) : wireBit k n a c = true ↔
    side a = false ∧ side c = true ∧ (block a = block c ∨ forward (block a) (block c) ∨
      (forward (block c) (block a) ∧ val a ≠ val c)) := by
  simp only [wireBit,nextBit,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,decide_eq_false_iff_not,side,forward,ne_eq,Fin.ext_iff,
    and_assoc,or_assoc,block,index,val]

variable (k n)

def order : Poset where
  code := ⟨total k n,fun a c => wireBit k n a c⟩
  isPoset := by
    show IsStrictOrder _ (fun a c : Site k n => wireBit k n a c = true)
    refine { irrefl := ?_, trans := ?_ }
    · intro a h
      obtain ⟨l,r,_⟩ := (wire_iff a a).mp h
      exact Bool.false_ne_true (l.symm.trans r)
    · intro a b c ab bc
      exact (Bool.false_ne_true (((wire_iff b c).mp bc).1.symm.trans
        ((wire_iff a b).mp ab).2.1)).elim

theorem short : (order k n).code.height ≤ 2 := by
  apply PosetCode.height_le
  refine heightLE_of_rank (fun a : Site k n => if side a then 1 else 0) 1 ?_ ?_
  · intro a c h
    obtain ⟨l,r,_⟩ := (wire_iff a c).mp h
    simp [l,r]
  · intro a; split <;> omega

theorem wiring : Wiring block val side forward (order k n).code.rel := by
  intro a c
  refine ⟨fun h => (wire_iff a c).mp h.1,fun h => ⟨(wire_iff a c).mpr h,?_⟩⟩
  intro z az zc
  exact Bool.false_ne_true (((wire_iff z c).mp zc).1.symm.trans ((wire_iff a z).mp az).2.1)

theorem widths : Search.coverWidth (order k n) ≤ Search.directedWidth (order k n) ∧
    Search.directedWidth (order k n) ≤ 4 * blocks k + 1 := by
  refine ⟨(Search.width_comparison _).1,((Search.directed_spec _).2.1 _).mp ?_⟩
  have p := palette block val side forward (Covers (order k n).code.rel) (wiring k n)
  rw [← show Fintype.card (Block k) = blocks k from Fintype.card_fin _]
  exact p

end HasseJump.Clique.Grid
