import MathProofs.DyadicRank.Division
import MathProofs.DyadicRank.WordField
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A bit-time charge for one word operation of Section 590. The column
counts are those of `Bits` on natural words: ripple addition, schoolbook
multiplication, restoring division and powering. Each adder column is
one visit. A visit moves three input bits and two output bits, each
charged with its address, and pays one loop index of the working width.
Shifting one word, selecting one operand and reading one indexed bit
cost at most seven transfers per processed bit. Inversion squares at the
residue width, not at the width of a packed CRT word. -/
namespace DyadicRank.StoredBit

structure Machine where
  address : ℕ
  word : ℕ
  residue : ℕ

/-- One data bit with its address. -/
def transfer (m : Machine) := 1 + m.address

/-- One adder column on a residue of width w: three input bits, two
output bits and one index, all at the working width w + 1. -/
def column (m : Machine) (w : ℕ) := 5 * transfer m + (w + 1)

/-- Whole-word shifts and selections, at most seven per processed bit. -/
def shifts (m : Machine) (w : ℕ) := 7 * w * (w + 1) * transfer m

/-- One conditional word selection at the end of an addition: the
selected register is read and the result written. -/
def select (m : Machine) (w : ℕ) := 2 * (w + 1) * transfer m

def addColumns (w : ℕ) := 2 * (w + 1)
def mulColumns (w : ℕ) := 4 * w * (w + 1)
def divColumns (w : ℕ) := w * (w + 1)
def invColumns (w : ℕ) := 2 * w * mulColumns w

def add (m : Machine) (w : ℕ) := addColumns w * column m w + select m w
def mul (m : Machine) (w : ℕ) := mulColumns w * column m w + shifts m w
def div (m : Machine) (w : ℕ) := divColumns w * column m w + shifts m w
/-- One squaring and one multiplication per bit of the exponent, and
one allowance for the exponent register and the selected operand. -/
def inverse (m : Machine) :=
  2 * m.residue * mul m m.residue + m.residue * shifts m m.residue

theorem inverse_eq (m : Machine) :
    inverse m = invColumns m.residue * column m m.residue +
      3 * m.residue * shifts m m.residue := by
  unfold inverse mul invColumns
  ring

section
variable {p : ℕ} [NeZero p]

theorem add_columns (b : ℕ) (hp : p ≤ 2 ^ b) (x y : ZMod p) :
    (DyadicRank.Bits.plus b p x.val y.val).2 = addColumns b := by
  simp only [DyadicRank.Bits.plus_spec b hp x y, addColumns]

theorem mul_columns (b : ℕ) (hp : p ≤ 2 ^ b) (x y : ZMod p) :
    (DyadicRank.Bits.times b p x.val b y.val).2 = mulColumns b := by
  simp only [DyadicRank.Bits.times_spec b hp x y, mulColumns]
  ring

theorem div_columns (b d x : ℕ) (hd : 0 < d) (hb : d ≤ 2 ^ b) (hx : x < 2 ^ b) :
    (DyadicRank.Bits.divide b d b x).2.2 = divColumns b := by
  simp only [DyadicRank.Bits.divide_spec b d hd hb b x hx, divColumns]

variable [Fact p.Prime]

omit [NeZero p] in
theorem inv_columns (b : ℕ) (hp : p ≤ 2 ^ b) (x : ZMod p) (hx : x ≠ 0) :
    (DyadicRank.Bits.reciprocal b p x.val).2 = invColumns b := by
  simp only [DyadicRank.Bits.reciprocal_spec b hp x hx, invColumns, mulColumns,
    DyadicRank.Bits.productCost]
  ring

end

theorem width_bounds {w A ℓ : ℕ} (hw : w ≤ ℓ ^ 2) (hA : A ≤ ℓ) (hℓ : 1 ≤ ℓ) :
    w + 1 ≤ 2 * ℓ ^ 2 ∧ 5 * (1 + A) + (w + 1) ≤ 12 * ℓ ^ 2 ∧ 1 + A ≤ 2 * ℓ := by
  have h1 : 1 ≤ ℓ ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h3 : ℓ ≤ ℓ ^ 2 :=
    (Nat.le_mul_of_pos_left ℓ (by omega)).trans_eq (Nat.pow_two ℓ).symm
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem add_le {m : Machine} {w ℓ : ℕ} (hA : m.address ≤ ℓ)
    (hℓ : 1 ≤ ℓ) (hw : w ≤ ℓ ^ 2) : add m w ≤ 56 * ℓ ^ 4 := by
  obtain ⟨h2, h4, h5⟩ := width_bounds hw hA hℓ
  have h6 : 8 * ℓ ^ 3 ≤ 8 * ℓ ^ 4 :=
    Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by omega) (by omega))
  unfold add column select transfer addColumns
  calc 2 * (w + 1) * (5 * (1 + m.address) + (w + 1)) + 2 * (w + 1) * (1 + m.address)
      ≤ 2 * (2 * ℓ ^ 2) * (12 * ℓ ^ 2) + 2 * (2 * ℓ ^ 2) * (2 * ℓ) :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h4)
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h5)
    _ = 48 * ℓ ^ 4 + 8 * ℓ ^ 3 := by ring
    _ ≤ 48 * ℓ ^ 4 + 8 * ℓ ^ 4 := Nat.add_le_add_left h6 _
    _ = 56 * ℓ ^ 4 := by ring

theorem mul_le {m : Machine} {w ℓ : ℕ} (hA : m.address ≤ ℓ)
    (hℓ : 1 ≤ ℓ) (h7 : w ≤ ℓ ^ 2) : mul m w ≤ 124 * ℓ ^ 6 := by
  obtain ⟨h2, h4, h5⟩ := width_bounds h7 hA hℓ
  have h8 : 28 * ℓ ^ 5 ≤ 28 * ℓ ^ 6 :=
    Nat.mul_le_mul_left 28 (Nat.pow_le_pow_right (by omega) (by omega))
  unfold mul column shifts transfer
  calc 4 * w * (w + 1) * (5 * (1 + m.address) + (w + 1)) + 7 * w * (w + 1) * (1 + m.address)
      ≤ ((4 * ℓ ^ 2) * (2 * ℓ ^ 2)) * (12 * ℓ ^ 2) + ((7 * ℓ ^ 2) * (2 * ℓ ^ 2)) * (2 * ℓ) := by
        exact Nat.add_le_add
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h2) h4)
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 7 h7) h2) h5)
    _ = 96 * ℓ ^ 6 + 28 * ℓ ^ 5 := by ring
    _ ≤ 96 * ℓ ^ 6 + 28 * ℓ ^ 6 := Nat.add_le_add_left h8 _
    _ = 124 * ℓ ^ 6 := by ring

theorem div_le {m : Machine} {w ℓ : ℕ} (hA : m.address ≤ ℓ)
    (hℓ : 1 ≤ ℓ) (h7 : w ≤ ℓ ^ 2) : div m w ≤ 52 * ℓ ^ 6 := by
  obtain ⟨h2, h4, h5⟩ := width_bounds h7 hA hℓ
  have h8 : 28 * ℓ ^ 5 ≤ 28 * ℓ ^ 6 :=
    Nat.mul_le_mul_left 28 (Nat.pow_le_pow_right (by omega) (by omega))
  unfold div column shifts transfer
  calc w * (w + 1) * (5 * (1 + m.address) + (w + 1)) + 7 * w * (w + 1) * (1 + m.address)
      ≤ ((ℓ ^ 2) * (2 * ℓ ^ 2)) * (12 * ℓ ^ 2) + ((7 * ℓ ^ 2) * (2 * ℓ ^ 2)) * (2 * ℓ) := by
        exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul h7 h2) h4)
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 7 h7) h2) h5)
    _ = 24 * ℓ ^ 6 + 28 * ℓ ^ 5 := by ring
    _ ≤ 24 * ℓ ^ 6 + 28 * ℓ ^ 6 := Nat.add_le_add_left h8 _
    _ = 52 * ℓ ^ 6 := by ring

theorem inverse_le {m : Machine} {ℓ : ℕ} (hA : m.address ≤ ℓ)
    (hℓ : 1 ≤ ℓ) (hr : m.residue ≤ ℓ) : inverse m ≤ 276 * ℓ ^ 7 := by
  have hr2 : m.residue ≤ ℓ ^ 2 :=
    hr.trans ((Nat.le_mul_of_pos_left ℓ (by omega)).trans_eq (Nat.pow_two ℓ).symm)
  have h := mul_le (m := m) (w := m.residue) hA hℓ hr2
  obtain ⟨h2, -, h5⟩ := width_bounds hr2 hA hℓ
  have h8 : 28 * ℓ ^ 5 ≤ 28 * ℓ ^ 7 :=
    Nat.mul_le_mul_left 28 (Nat.pow_le_pow_right (by omega) (by omega))
  unfold inverse shifts transfer
  calc 2 * m.residue * mul m m.residue +
        m.residue * (7 * m.residue * (m.residue + 1) * (1 + m.address))
      ≤ 2 * ℓ * (124 * ℓ ^ 6) + ℓ * (7 * ℓ * (2 * ℓ ^ 2) * (2 * ℓ)) :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hr) h)
        (Nat.mul_le_mul hr
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 7 hr) h2) h5))
    _ = 248 * ℓ ^ 7 + 28 * ℓ ^ 5 := by ring
    _ ≤ 248 * ℓ ^ 7 + 28 * ℓ ^ 7 := Nat.add_le_add_left h8 _
    _ = 276 * ℓ ^ 7 := by ring

end DyadicRank.StoredBit
