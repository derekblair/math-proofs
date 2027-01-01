import MathProofs.DyadicRank.MomentShoreDigits

/-! Count instructions when forming the syntax. A binary constructor
adds the two child lengths with carry-in one. Its carry-out belongs
to the answer, so a longer parent needs no second addition. -/
noncomputable section
namespace DyadicRank.MomentEmit
open Tape (Formula)
open Tape.Formula (size gather)
open Batch (bits)
variable {I V : Type}

structure Draft (I : Type) where
  expr : Formula I
  length : ℕ
  cells : ℕ
  columns : ℕ

structure Built (a : Draft I) (f : Formula I) : Prop where
  expr : a.expr = f
  length : a.length = f.size
  cells : a.cells ≤ f.size
  columns : a.columns ≤ f.size * bits f.size

def combine (x y : ℕ) := Bits.adc (max (bits x) (bits y)) x y 1

theorem combine_eq (x y : ℕ) : combine x y = (x+y+1,max (bits x) (bits y)) :=
  Bits.adc_spec _ _ _ _
    ((Batch.lt_two_pow x).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
    ((Batch.lt_two_pow y).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
    (by decide)

def lit (z : ℤ) : Draft I := ⟨.lit z,1,1,0⟩
def input (i : I) : Draft I := ⟨.leaf i,2,1,0⟩

def pair (m : Bool) (a b : Draft I) : Draft I :=
  let z := combine a.length b.length
  ⟨.node m a.expr b.expr,z.1,a.cells+b.cells+1,a.columns+b.columns+z.2⟩

theorem lit_ok (z : ℤ) : Built (lit z : Draft I) (.lit z) :=
  ⟨rfl,rfl,le_rfl,Nat.zero_le _⟩

theorem input_ok (i : I) : Built (input i) (.leaf i) :=
  ⟨rfl,rfl,(by decide : 1 ≤ 2),Nat.zero_le _⟩

theorem pair_ok (m : Bool) {a b : Draft I} {f g : Formula I}
    (ha : Built a f) (hb : Built b g) :
    Built (pair m a b) (.node m f g) := by
  have hl := Batch.bits_mono (show f.size ≤ f.size+g.size+1 by omega)
  have hr := Batch.bits_mono (show g.size ≤ f.size+g.size+1 by omega)
  constructor
  · exact congrArg₂ (Formula.node m) ha.expr hb.expr
  · simp only [pair,combine_eq,ha.length,hb.length,size]
  · exact Nat.succ_le_succ (Nat.add_le_add ha.cells hb.cells)
  · simp only [pair,combine_eq,ha.length,hb.length,size]
    rw [Nat.succ_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add
      (ha.columns.trans (Nat.mul_le_mul_left _ hl))
      (hb.columns.trans (Nat.mul_le_mul_left _ hr))) (max_le hl hr)

def series (f : V → Draft I) : List V → Draft I
  | [] => lit 0
  | j::js => pair false (series f js) (f j)

def total (s : Finset V) (f : V → Draft I) := series f s.toList

theorem total_ok (s : Finset V) {f : V → Draft I} {g : V → Formula I}
    (h : ∀ j, Built (f j) (g j)) : Built (total s f) (gather s g) := by
  unfold total gather
  induction s.toList with
  | nil => exact lit_ok 0
  | cons j js ih => exact pair_ok false ih (h j)

def sizeUp : Formula I → Draft I
  | .lit z => lit z
  | .leaf i => input i
  | .node m f g => pair m (sizeUp f) (sizeUp g)

theorem sizeUp_ok (f : Formula I) : Built (sizeUp f) f := by
  induction f with
  | lit z => exact lit_ok z
  | leaf i => exact input_ok i
  | node m _ _ h g => exact pair_ok m h g

end DyadicRank.MomentEmit
