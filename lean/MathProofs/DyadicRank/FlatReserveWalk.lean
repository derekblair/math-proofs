import MathProofs.DyadicRank.FlatReserveRelease

/-! Two bounded adders per directory cell. The first cursor here
starts at the absolute base, not at the relative offset zero. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth advance advance_spec before)
open Arena (Word narrow narrow_ok)
open Slab (Bank fetch fetch_probes)
variable {A k m c i : ℕ} {a : Pool m c} {b : Bank}

def absWalk (A k c : ℕ) (b : Bank) :
    ℕ → (Word A × Word (cursorWidth c)) × ℕ × ℕ
  | 0 => ((narrow A k,narrow _ 0),0,0)
  | j+1 =>
    let t := absWalk A k c b j
    let d := cursorWidth c
    let x := fetch d t.1.1.val b
    let u := advance A t.1.1.val d
    let v := advance d t.1.2.val x.1.val
    ((u.1,v.1),t.2.1+x.2,t.2.2+(u.2+v.2))

theorem Image.absWalk_eq (h : Image k a b) (hs : stop k m c < 2^A) (hi : i ≤ m) :
    absWalk A k c b i = ((narrow A (k+i*cursorWidth c),narrow (cursorWidth c) (a.pos i)),
      i*cursorWidth c,i*(A+cursorWidth c)) := by
  induction i with
  | zero => simp only [absWalk,Pool.pos,Nat.zero_mul,Nat.add_zero]
  | succ j ih =>
    have hd := cell_end (cursorWidth c) hi
    have hu : k+j*cursorWidth c+cursorWidth c < 2^A := by unfold stop base at hs; omega
    have hv := (h.fits.addresses hi).2.2.2
    have hx := narrow_ok A (k+j*cursorWidth c) (by omega)
    have hy := narrow_ok (cursorWidth c) (a.pos j) (by omega)
    have he : (fetch (cursorWidth c) (k+j*cursorWidth c) b).1.val = a.len j :=
      congrArg Prod.fst (h.cell_eq hi)
    simp only [absWalk,ih (by omega),hx,hy,he,(advance_spec hu).1,(advance_spec hv).1,
      fetch_probes,Nat.succ_mul,Pool.pos,Nat.add_assoc]

def checkedReturn (k m c : ℕ) (top : Word A) (b : Bank) : (Bool × Word A) × ℕ × ℕ :=
  let r := frontierCheck k m c top
  if r.1 then
    let t := absWalk A k c b m
    let z := before (narrow (cursorWidth c) 0) t.1.2
    (if z.1 then (false,top) else (true,narrow A k),t.2.1,r.2+z.2+t.2.2)
  else ((false,top),0,r.2)

theorem Image.checkedReturn_eq (h : Image k a b) (top : Word A) :
    let t := giveBack k m c top b
    checkedReturn k m c top b =
      (t.1,t.2.1,t.2.2 + if stop k m c = top.val then m*(A+cursorWidth c) else 0) := by
  by_cases he : stop k m c = top.val
  · simp only [checkedReturn,giveBack,frontierCheck_eq,decide_eq_true_eq,ite_eq_left he,
      h.absWalk_eq (he.trans_lt top.isLt) le_rfl,h.tally_eq le_rfl]
  · simp only [checkedReturn,giveBack,frontierCheck_eq,decide_eq_true_eq,ite_eq_right he,Nat.add_zero]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
