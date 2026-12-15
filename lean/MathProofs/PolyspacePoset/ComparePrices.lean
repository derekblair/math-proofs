import MathProofs.PolyspacePoset.Prices

/-! Compare the unreduced prices by two bit multiplications followed
by a borrow test. The strict width bound prevents modular wraparound. -/
namespace PolyspacePoset.Volume
open Machine Serial

def crossProduct (d x y : ℕ) := shiftAdd (digits d) (x : Word d) y

theorem product_out {d x y : ℕ} (hy : y < 2^digits d) (h : x*y < 2^digits d) :
    (crossProduct d x y).out.val = x*y := by
  rw [crossProduct,shiftAdd_out _ _ hy,← Nat.cast_mul,ZMod.val_natCast]
  exact Nat.mod_eq_of_lt h

def comparePrice (d : ℕ) (a b : Fraction) : Job Bool :=
  let x := crossProduct d a.top b.bottom
  let y := crossProduct d b.top a.bottom
  let z := subtract (digits d) y.out.val x.out.val 0
  ⟨!z.out.2,together x.cost (together y.cost (together z.cost unit))⟩

def compareFee (d : ℕ) := mulFee d + (mulFee d + (addFee d + 1))

theorem comparison {a b : Fraction} {r s : ℚ} {i d : ℕ}
    (h : Represents a r i) (g : Represents b s i) (size : i+i < digits d) :
    ((comparePrice d a b).out = true ↔ r ≤ s) ∧
      Within (comparePrice d a b) (compareFee d) (compareFee d) := by
  have bound : 2^i * 2^i < 2^digits d := by
    rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) size
  have small : 2^i < 2^digits d := Nat.pow_lt_pow_right (by decide) (by omega)
  have x := (Nat.mul_le_mul h.top g.bottom).trans_lt bound
  have y := (Nat.mul_le_mul g.top h.bottom).trans_lt bound
  have ex := product_out (g.bottom.trans_lt small) x
  have ey := product_out (h.bottom.trans_lt small) y
  obtain ⟨w,e,t⟩ := subtract_spec y x (c := 0) (by decide)
  unfold comparePrice
  dsimp only
  rw [ex,ey]
  constructor
  · rw [← h.value,← g.value,div_le_div_iff₀ (by exact_mod_cast h.pos) (by exact_mod_cast g.pos),
      Bool.not_eq_true']
    rw [← Nat.cast_mul,← Nat.cast_mul,Nat.cast_le]
    cases k : (subtract (digits d) (b.top*a.bottom) (a.top*b.bottom) 0).out.2 <;>
      rw [k] at e <;> simp only [ite_true,Bool.false_eq_true,ite_false,Bool.true_eq_false,
        true_iff,false_iff] at e ⊢ <;> omega
  · apply local_within
    simp only [localCost,together,crossProduct,shiftAdd_time,t,unit,compareFee,mulFee,addFee,le_refl]

variable {α : Type} [DecidableEq α] [PartialOrder α] [DecidableLT α]

def pick (xs : List α) (a b : Method) : Job Method :=
  let c := comparePrice (xs.length+35) (unscaled xs a) (unscaled xs b)
  ⟨if c.out then a else b,together c.cost unit⟩

theorem pick_spec (xs : List α) (a b : Method) :
    (pick xs a b).out = cheaper (quoteFor xs) a b ∧
    (pick xs a b).cost.time ≤ compareFee (xs.length+35)+1 := by
  have k := comparison (d := xs.length+35) (represents_quote xs a) (represents_quote xs b)
    (by
      unfold digits
      zify
      nlinarith [sq_nonneg ((xs.length:ℤ)-35)])
  exact ⟨if_congr k.1 rfl rfl,Nat.add_le_add_right k.2.1 _⟩

def selectBits (xs : List α) : Job Method :=
  let l := pick xs .U .A
  let r := pick xs .B .C
  let k := pick xs l.out r.out
  ⟨k.out,together l.cost (together r.cost k.cost)⟩

def selectionFee (n : ℕ) := 3*(compareFee (n+35)+1)

theorem selection_spec (xs : List α) :
    (selectBits xs).out = select xs ∧
    Within (selectBits xs) (selectionFee xs.length) (selectionFee xs.length) := by
  constructor
  · simp only [selectBits,select,(pick_spec ..).1]
  · apply local_within
    unfold localCost selectBits selectionFee
    simp only [together]
    have a := (pick_spec xs .U .A).2
    have b := (pick_spec xs .B .C).2
    have c := (pick_spec xs (pick xs .U .A).out (pick xs .B .C).out).2
    omega

open Poly in
theorem selection_poly : Poly selectionFee := by
  have k := var.add (const 35)
  have d := (k.add (k.mul k)).add (const 1)
  have plus := ((const 32).mul d).add (const 1)
  have e := d.add (const 1)
  have m := (d.mul ((e.add plus).add plus)).add e
  exact (const 3).mul ((m.add (m.add (plus.add (const 1)))).add (const 1))

end PolyspacePoset.Volume
