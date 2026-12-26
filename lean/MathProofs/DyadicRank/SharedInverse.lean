import MathProofs.DyadicRank.SharedSquare

/-! Depth-first quadrant inversion with materialized residuals, joins
and multiplication results. Each charge follows the data dependencies.
The six products of a residual and a join fit the seven reserved. -/
noncomputable section
namespace DyadicRank.Shared
open Matrix SevenProduct SevenWords
open Cache.Slots.Deferred.Direct

variable {m S : ℕ}

def blockMul (E : Engine) (m : ℕ) (A X : Block ℕ (2^m)) :=
  let e := halves m
  let z := E (2^(m+1)) (A.submatrix e.symm e.symm) (X.submatrix e.symm e.symm)
  (z.1.submatrix e e,z.2)

theorem blockMul_eq (B q t : ℕ) (h : 2^(m+1) ≤ S) (A X : Block ℕ (2^m)) :
    blockMul (prepare S B q t) m A X =
      (Quadrants.liftOp m (kernel S B q (m+1)) A X,cropCost B t (2^(m+1))) := by
  simp only [blockMul,prepare_eq,Quadrants.liftOp,kernel,ite_eq_left h]

def combineCost (B t d : ℕ) := d^2*(price B + 6*t)

def residual (E : Engine) (B q t m : ℕ) (A X : Block ℕ (2^m)) :=
  let u := blockMul E m A X
  let v := blockMul E m u.1 A
  (hold (Quadrants.diff B q m A v.1),u.2+v.2+combineCost B t (2^(m+1)))

def merge (E : Engine) (B q t m : ℕ) (A X Y : Block ℕ (2^m)) :=
  let u := blockMul E m X A
  let L := hold (Quadrants.diff B q m 1 u.1)
  let v := blockMul E m A X
  let R := hold (Quadrants.diff B q m 1 v.1)
  let w := blockMul E m L Y
  let z := blockMul E m w.1 R
  (hold (Quadrants.plus B q m X z.1),u.2+v.2+w.2+z.2+3*combineCost B t (2^(m+1)))

def resCost (B t d : ℕ) := 2*cropCost B t d + combineCost B t d
def mergeCost (B t d : ℕ) := 4*cropCost B t d + 3*combineCost B t d

theorem residual_eq (B q t : ℕ) (h : 2^(m+1) ≤ S) (A X : Block ℕ (2^m)) :
    residual (prepare S B q t) B q t m A X =
      (Quadrants.resW (kernel S B q) B q m A X,resCost B t (2^(m+1))) := by
  simp only [residual,blockMul_eq B q t h,hold_eq,Quadrants.resW,resCost,two_mul]

theorem merge_eq (B q t : ℕ) (h : 2^(m+1) ≤ S) (A X Y : Block ℕ (2^m)) :
    merge (prepare S B q t) B q t m A X Y =
      (Quadrants.joinW (kernel S B q) B q m A X Y,mergeCost B t (2^(m+1))) := by
  simp only [merge,blockMul_eq B q t h,hold_eq,Quadrants.joinW,mergeCost]
  exact Prod.ext rfl (by dsimp only; omega)

/-- The quadrant returned by either off-diagonal call is embedded
on the opposite side. Only the views of the zero blocks are free. -/
def inverse (E : Engine) (B q t : ℕ) : (m : ℕ) → Sq ℕ (2^m) → Sq ℕ (2^m) × ℕ
  | 0, A =>
    let x := A 0 0
    let y := if x = 0 then 0 else (Bits.reciprocal B q x).1
    (hold (of fun _ _ => y),(2*B+1)*(price B+6*t))
  | m+1, A =>
    let e := halves m
    let H := A.submatrix e e
    let a := inverse E B q t m H.toBlocks₁₁
    let X := fromBlocks a.1 0 0 0
    let b := residual E B q t m H X
    let c := inverse E B q t m b.1.toBlocks₁₂
    let Y := fromBlocks 0 0 c.1 0
    let d := residual E B q t m b.1 Y
    let f := inverse E B q t m d.1.toBlocks₂₁
    let Z := fromBlocks 0 f.1 0 0
    let g := residual E B q t m d.1 Z
    let k := inverse E B q t m g.1.toBlocks₂₂
    let W := fromBlocks 0 0 0 k.1
    let u := merge E B q t m d.1 Z W
    let v := merge E B q t m b.1 Y u.1
    let w := merge E B q t m H X v.1
    (w.1.submatrix e.symm e.symm,a.2+b.2+c.2+d.2+f.2+g.2+k.2+u.2+v.2+w.2)

def inverseCost (B t : ℕ) : ℕ → ℕ
  | 0 => (2*B+1)*(price B+6*t)
  | m+1 => 4*inverseCost B t m + 3*(resCost B t (2^(m+1)) + mergeCost B t (2^(m+1)))

set_option maxHeartbeats 1200000 in
theorem inverse_eq (B q t : ℕ) (h : 2^m ≤ S) (A : Sq ℕ (2^m)) :
    inverse (prepare S B q t) B q t m A =
      (Quadrants.run (kernel S B q) B q m A,inverseCost B t m) := by
  induction m with
  | zero => simp only [inverse,hold_eq,Quadrants.run,inverseCost]
  | succ m ih =>
    have hs : 2^m ≤ S := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ m)).trans h
    simp only [inverse,ih hs,residual_eq B q t h,merge_eq B q t h,Quadrants.run,inverseCost]
    exact Prod.ext rfl (by dsimp only; omega)

/-- The spare square, its crop and one scalar reservation per layer
are precisely the difference between the two ledgers. -/
def spare (B t : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => 4*spare B t m + 3*(cropCost B t (2^(m+1)) + price B + 6*t)

theorem inverse_balance (B t m : ℕ) :
    inverseCost B t m + spare B t m = Quadrants.work B m + inverseMoves B m*t := by
  induction m with
  | zero =>
    rw [inverseCost,spare,Quadrants.work,inverseMoves]
    ring
  | succ m ih =>
    rw [inverseCost,spare,Quadrants.work,inverseMoves]
    unfold resCost mergeCost combineCost cropCost squareCost Rank48.layer layerMoves
    linear_combination 4*ih

end DyadicRank.Shared
