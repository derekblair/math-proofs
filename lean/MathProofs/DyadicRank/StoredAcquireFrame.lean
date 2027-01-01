import MathProofs.DyadicRank.StoredEdgeRun
import MathProofs.DyadicRank.Division

/-! The external bank starts with the weights. Its remaining length
determines the number of pairs. In particular the caller of frame
does not know the number of directed occurrences. A unit divisor
keeps the empty graph out of the zero-divisor case. -/
namespace DyadicRank.StoredAcquire
open Arena (narrow_ok)
open Batch (bits)
open TileController (below below_spec)
variable {B n p M D e : ℕ}

def sites (n p : ℕ) := (2+p)*n
def front (n p M : ℕ) := sites n p * (bits M+1)
def pitch (n : ℕ) := max 1 (bits n + bits n)
def size (n p M e : ℕ) := front n p M + (e+n)*pitch n

structure Fits (B n p M D : ℕ) : Prop where
  roles : 2+p < 2^B
  host : n < 2^B
  weight : bits M+1 < 2^B
  pair : pitch n < 2^B
  stop : D < 2^B
  base : front n p M < 2^B

theorem Fits.count (h : Fits B n p M D) : sites n p < 2^B :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos (bits M))).trans_lt h.base

/-- At fixed widths, bill the three comparisons, both subtractions,
the division, two products and four control operations. -/
def frameFee (B : ℕ) := 2*(2*B*B)+5*B+B*(B+1)+4

def frame (B n p M D : ℕ) :=
  let t := Wide.multiply B (2+p) B n
  let v := Wide.multiply B t.1 B (bits M+1)
  let a := below B D v.1
  if a.1 then (none,t.2+v.2+a.2+1) else
    let x := Barrel.subtractWord B D v.1
    let q := Bits.divide B (pitch n) B x.1.val
    let b := below B q.1 n
    let c := Bits.zeroTest B q.2.1
    let y := Barrel.subtractWord B q.1 n
    (if b.1 || !c.1 then none else some (y.1.val,t.1,v.1),
      t.2+v.2+a.2+x.2+q.2.2+b.2+c.2+y.2+4)

theorem frame_short (h : Fits B n p M D) (hd : D < front n p M) :
    frame B n p M D = (none,2*B*B+2*B*B+B+1) := by
  have ht : Wide.multiply B (2+p) B n = (sites n p,2*B*B) :=
    Wide.multiply_spec B (2+p) B n h.roles h.host h.count
  have hv : Wide.multiply B (sites n p) B (bits M+1) = (front n p M,2*B*B) :=
    Wide.multiply_spec B (sites n p) B (bits M+1) h.count h.weight h.base
  simp only [frame,ht,hv,below_spec _ _ _ h.stop h.base,decide_eq_true hd,ite_true]

theorem frame_spec (h : Fits B n p M D) (hd : front n p M ≤ D) :
    let r := D-front n p M
    let k := r/pitch n
    let z := frame B n p M D
    z.1 = (if k < n ∨ r%pitch n ≠ 0 then none else some (k-n,sites n p,front n p M)) ∧
      z.2 = frameFee B := by
  intro r k
  have ht : Wide.multiply B (2+p) B n = (sites n p,2*B*B) :=
    Wide.multiply_spec B (2+p) B n h.roles h.host h.count
  have hv : Wide.multiply B (sites n p) B (bits M+1) = (front n p M,2*B*B) :=
    Wide.multiply_spec B (sites n p) B (bits M+1) h.count h.weight h.base
  have hr : r < 2^B := (Nat.sub_le _ _).trans_lt h.stop
  have hk : k < 2^B := (Nat.div_le_self _ _).trans_lt hr
  have hp : 0 < pitch n := le_max_left 1 (bits n + bits n)
  have hq : Bits.divide B (pitch n) B r = (k,r%pitch n,B*(B+1)) :=
    Bits.divide_spec B (pitch n) hp h.pair.le B r hr
  have hm := (Nat.mod_lt r hp).trans h.pair
  have hy : (Barrel.subtractWord B k n).2 = B := by
    have hx : 2^B-1-n < 2^B := by have := Nat.two_pow_pos B; omega
    simp only [Barrel.subtractWord,Bits.adc_spec B _ _ 1 hk hx (by decide)]
  simp only [frame,ht,hv,below_spec _ _ _ h.stop h.base,decide_eq_false (not_lt.mpr hd),
    Bool.false_eq_true,ite_false,Barrel.subtractWord_spec h.stop hd]
  rw [narrow_ok _ _ hr,hq]
  simp only [below_spec _ _ _ hk h.host,Bits.zeroTest_spec B hm,hy,Bool.or_eq_true,
    decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  refine ⟨?_,by unfold frameFee; ring⟩
  by_cases hs : k < n ∨ r%pitch n ≠ 0
  · simp only [ite_eq_left hs]
  · have hn : n ≤ k := by omega
    simp only [ite_eq_right hs,Barrel.subtractWord_spec hk hn,
      narrow_ok _ _ ((Nat.sub_le k n).trans_lt hk)]

theorem frame_ok (h : Fits B n p M (size n p M e)) :
    frame B n p M (size n p M e) = (some (e,sites n p,front n p M),frameFee B) := by
  obtain ⟨hz,hc⟩ := frame_spec h (Nat.le_add_right _ _)
  have hp : 0 < pitch n := le_max_left 1 (bits n + bits n)
  have hq := (Nat.div_mod_unique hp).mpr
    (show 0+pitch n*(e+n) = (e+n)*pitch n ∧ 0 < pitch n from
      ⟨by rw [Nat.zero_add,Nat.mul_comm],hp⟩)
  refine Prod.ext ?_ hc
  rw [hz,size,Nat.add_sub_cancel_left,hq.1,hq.2,ite_eq_right (by omega),Nat.add_sub_cancel]

end DyadicRank.StoredAcquire
