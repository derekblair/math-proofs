import MathProofs.PolyspacePoset.Machine

/-! Bit-serial implementations of the two ring primitives. Division
by two and remainder modulo two denote advancing an input head and
reading its current bit. The carry computation has three Boolean inputs.
Each column reserves 32 bit accesses and 32 bits, even if none of the
working bits are recycled. -/

namespace PolyspacePoset.Machine

def digits (n : ℕ) := n+n*n+1

def fixed (k : ℕ) : Cost := ⟨k,k,le_rfl⟩

def ripple : ℕ → ℕ → ℕ → ℕ → Job ℕ
  | 0, _, _, _ => ⟨0,unit⟩
  | d+1, x, y, c =>
    let z := x%2 + y%2 + c
    let next := ripple d (x/2) (y/2) (z/2)
    ⟨z%2 + 2*next.out,together (fixed 32) next.cost⟩

theorem ripple_spec (d x y c : ℕ) :
    (ripple d x y c).out = (x+y+c) % 2^d ∧ (ripple d x y c).cost.time = 32*d+1 := by
  induction d generalizing x y c with
  | zero => simp [ripple,unit,Nat.mod_one]
  | succ d ih =>
    obtain ⟨e,t⟩ := ih (x/2) (y/2) ((x%2+y%2+c)/2)
    simp only [ripple,e,t,together,fixed]
    constructor
    · rw [pow_succ',Nat.mod_mul (a := 2) (b := 2^d)]
      rw [show (x%2+y%2+c)%2 = (x+y+c)%2 by omega,
        show x/2+y/2+(x%2+y%2+c)/2 = (x+y+c)/2 by omega]
    · omega

theorem carry_bit (x y c : ℕ) (hc : c ≤ 1) : (x%2+y%2+c)/2 ≤ 1 := by omega

variable {n : ℕ}

def addBits (x y : Word n) : Job (Word n) :=
  let a := ripple (digits n) x.val y.val 0
  ⟨a.out,a.cost⟩

def addFee (n : ℕ) := 32*digits n+1

theorem addBits_out (x y : Word n) : (addBits x y).out = x+y := by
  simp only [addBits,(ripple_spec ..).1,Nat.add_zero]
  rw [show (x.val + y.val) % 2^digits n = (x+y).val from (ZMod.val_add x y).symm,
    ZMod.natCast_zmod_val]

theorem addBits_time (x y : Word n) : (addBits x y).cost.time = addFee n :=
  (ripple_spec ..).2

/-- Double the running multiplicand and consume one multiplier bit.
The accumulation on return uses another full-width adder. -/
def shiftAdd : ℕ → Word n → ℕ → Job (Word n)
  | 0, _, _ => ⟨0, fixed (digits n + 1)⟩
  | d+1, x, y =>
    let dbl := addBits x x
    let t := shiftAdd d dbl.out (y/2)
    let u := addBits t.out (if y%2 = 0 then 0 else x)
    ⟨u.out,together (fixed (digits n + 1)) (together dbl.cost (together t.cost u.cost))⟩

theorem shiftAdd_out (d : ℕ) (x : Word n) {y : ℕ} (h : y < 2^d) :
    (shiftAdd d x y).out = x * (y : Word n) := by
  induction d generalizing x y with
  | zero =>
    have : y = 0 := by simpa using h
    simp [shiftAdd,this]
  | succ d ih =>
    rw [pow_succ] at h
    have half : y/2 < 2^d := (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    simp only [shiftAdd,addBits_out,ih _ half]
    have e : (y : Word n) = (↑(y%2) : Word n) + 2 * ↑(y/2) := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
        congrArg (Nat.cast : ℕ → Word n) (Nat.mod_add_div y 2).symm
    rw [e]
    rcases Nat.mod_two_eq_zero_or_one y with h | h <;> simp [h] <;> ring

def mulFee (n : ℕ) :=
  digits n * (digits n + 1 + addFee n + addFee n) + (digits n + 1)

theorem shiftAdd_time (d : ℕ) (x : Word n) (y : ℕ) :
    (shiftAdd d x y).cost.time =
      d * (digits n + 1 + addFee n + addFee n) + (digits n + 1) := by
  induction d generalizing x y with
  | zero => simp [shiftAdd,fixed]
  | succ d ih =>
    simp only [shiftAdd,fixed,together,addBits_time,ih,Nat.succ_mul]
    omega

theorem mulBits_spec (x y : Word n) :
    let z := shiftAdd (digits n) x y.val
    z.out = x*y ∧ Within z (mulFee n) (mulFee n) := by
  exact ⟨(shiftAdd_out _ x (ZMod.val_lt y)).trans
    (by rw [ZMod.natCast_zmod_val]),local_within (shiftAdd_time ..).le⟩

end PolyspacePoset.Machine
