import MathProofs.DyadicRank.PrimeShift

/-! Wire indices for the two fixed shifts. Split each bank output
twice into four taps. The first two feed the two shift directions,
the other two feed the carry test and recovery on the low cell. -/
namespace DyadicRank.Radix.PrimeTape.Shift
open Arena
variable {L b : ℕ}

def forkBit (x : Bool) : (Bool × Bool) × ℕ := ((x,x),1)

def taps (x : Bool) :=
  let r := forkBit x
  let s := forkBit r.1.1
  let t := forkBit r.1.2
  ((s.1,t.1),r.2+s.2+t.2)

theorem taps_spec (x : Bool) : taps x = (((x,x),(x,x)),3) := rfl

/-- One serial distributor. The last unused output is also charged. -/
def fan (d : Bool) : (n : ℕ) → (Fin n → Bool) × ℕ
  | 0 => (fun _ => false,0)
  | n+1 =>
    let z := forkBit d
    let r := fan z.1.2 n
    (Fin.cons z.1.1 r.1,r.2+z.2)

theorem fan_spec (d : Bool) (n : ℕ) : fan d n = ((fun _ => d),n) := by
  induction n with
  | zero =>
    refine Prod.ext ?_ rfl
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [fan,forkBit,ih]
    refine Prod.ext ?_ rfl
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp only [Fin.cons_succ]

/-- Zero extension supplies ties for all missing high sources.
Only the outer choice varies during a run. -/
def routeBit (rev : Bool) (u : Word L) (d : Word b) (j : Fin L) : Bool :=
  if (fan rev L).1 j then (taps (u.val.testBit (j.val+b))).1.1.1
  else if j.val < b then d.val.testBit j.val else (taps (u.val.testBit (j.val-b))).1.1.2

theorem routeBit_eq (rev : Bool) (u : Word L) (d : Word b) (j : Fin L) :
    routeBit rev u d j = (bank rev u d).val.testBit j.val := by
  cases rev with
  | false =>
    change routeBit false u d j = ((d.val + 2^b*u.val) % 2^L).testBit j.val
    rw [Nat.testBit_mod_two_pow,decide_eq_true j.isLt,Bool.true_and,
      Nat.add_comm d.val,Nat.testBit_two_pow_mul_add _ d.isLt]
    simp [routeBit,fan_spec,taps_spec]
  | true =>
    change routeBit true u d j = (Barrel.down b u).val.testBit j.val
    rw [Barrel.down_val,Nat.testBit_div_two_pow]
    simp [routeBit,fan_spec,taps_spec]

theorem high_zero (u : Word L) (j : ℕ) (hj : L ≤ j) :
    u.val.testBit j = false :=
  Nat.testBit_lt_two_pow (u.isLt.trans_le (Nat.pow_le_pow_right (by decide) hj))

theorem low_taps (u : Word L) (j : Fin b) :
    (taps (u.val.testBit j.val)).1.2 =
      ((lowCell b u).val.testBit j.val,(lowCell b u).val.testBit j.val) := by
  change _ = ((u.val % 2^b).testBit j.val,(u.val % 2^b).testBit j.val)
  rw [taps_spec,Nat.testBit_mod_two_pow,decide_eq_true j.isLt,Bool.true_and]

/-- First term reads, selects and writes. The rest distributes
the phase and the data, including all unused taps. -/
def shiftUnits (L : ℕ) := 3*L + (fan false L).2 + L*(taps false).2

theorem shiftUnits_eq (L : ℕ) : shiftUnits L = 7*L := by
  simp only [shiftUnits,fan_spec,taps_spec]
  ring

end DyadicRank.Radix.PrimeTape.Shift
