import MathProofs.DyadicRank.Division
import MathProofs.DyadicRank.WordField

/-! A bit-time charge for one word operation of Section 591. The column
counts are those of `Bits` on natural words: ripple addition, schoolbook
multiplication, restoring division and powering. Each adder column is
one visit. A visit moves three input bits and two output bits, each
charged with its address, and pays one loop index of the operand width.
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
  simp only [DyadicRank.Bits.divide_spec b d hd hb b hx, divColumns]

variable [Fact p.Prime]

theorem inv_columns (b : ℕ) (hp : p ≤ 2 ^ b) (x : ZMod p) (hx : x ≠ 0) :
    (DyadicRank.Bits.reciprocal b p x.val).2 = invColumns b := by
  simp only [DyadicRank.Bits.reciprocal_spec b hp x hx, invColumns,
    DyadicRank.Bits.productCost]
  ring

end

theorem width_bounds {w A λ : ℕ} (hw : w ≤ λ ^ 2) (hA : A ≤ λ) (hλ : 1 ≤ λ) :
    w + 1 ≤ 2 * λ ^ 2 ∧ 5 * (1 + A) + (w + 1) ≤ 12 * λ ^ 2 ∧ 1 + A ≤ 2 * λ := by
  have h1 : 1 ≤ λ ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h3 : λ ≤ λ ^ 2 :=
    (Nat.le_mul_of_pos_left λ (by omega)).trans_eq (Nat.pow_two λ).symm
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem add_le {m : Machine} {w λ : ℕ} (hw : m.word ≤ λ ^ 2) (hA : m.address ≤ λ)
    (hλ : 1 ≤ λ) (hw' : w ≤ m.word) : add m w ≤ 56 * λ ^ 4 := by
  obtain ⟨h2, h4, h5⟩ := width_bounds ((le_trans hw' hw)) hA hλ
  have h6 : 8 * λ ^ 3 ≤ 8 * λ ^ 4 :=
    Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by omega) (by omega))
  unfold add column select transfer addColumns
  calc (2 * (w + 1)) * (5 * (1 + m.address) + (w + 1)) + 2 * (w + 1) * (1 + m.address)
      ≤ 2 * (2 * λ ^ 2) * (12 * λ ^ 2) + (4 * λ ^ 2) * (2 * λ) :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h4)
        (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h2) h5)
    _ = 48 * λ ^ 4 + 8 * λ ^ 3 := by ring
    _ ≤ 48 * λ ^ 4 + 8 * λ ^ 4 := Nat.add_le_add_left h6 _
    _ = 56 * λ ^ 4 := by ring

theorem mul_le {m : Machine} {w λ : ℕ} (hw : m.word ≤ λ ^ 2) (hA : m.address ≤ λ)
    (hλ : 1 ≤ λ) (hw' : w ≤ m.word) : mul m w ≤ 124 * λ ^ 6 := by
  obtain ⟨h2, h4, h5⟩ := width_bounds ((le_trans hw' hw)) hA hλ
  have h7 : w ≤ λ ^ 2 := le_trans hw' hw
  have h8 : 28 * λ ^ 5 ≤ 28 * λ ^ 6 :=
    Nat.mul_le_mul_left 28 (Nat.pow_le_pow_right (by omega) (by omega))
  unfold mul column shifts transfer
  calc 4 * w * (w + 1) * (5 * (1 + m.address) + (w + 1)) + 7 * w * (w + 1) * (1 + m.address)
      = (4 * w * (w + 1)) * (5 * (1 + m.address) + (w + 1)) +
          (w * (w + 1)) * (7 * (1 + m.address)) := by ring
    _ ≤ ((4 * λ ^ 2) * (2 * λ ^ 2)) * (12 * λ ^ 2) +
          (λ ^ 2 * (2 * λ ^ 2)) * (7 * (2 * λ)) := by
        refine Nat.add_le_add
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h2) h4)
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h2)
            (Nat.mul_le_mul_left 7 h5))
    _ = 96 * λ ^ 6 + 28 * λ ^ 5 := by ring
    _ ≤ 96 * λ ^ 6 + 28 * λ ^ 6 := Nat.add_le_add_left h8 _
    _ = 124 * λ ^ 6 := by ring

theorem div_le {m : Machine} {w λ : ℕ} (hw : m.word ≤ λ ^ 2) (hA : m.address ≤ λ)
    (hλ : 1 ≤ λ) (hw' : w ≤ m.word) : div m w ≤ 52 * λ ^ 6 := by
  obtain ⟨h2, h4, h5⟩ := width_bounds ((le_trans hw' hw)) hA hλ
  have h7 : w ≤ λ ^ 2 := le_trans hw' hw
  have h8 : 28 * λ ^ 5 ≤ 28 * λ ^ 6 :=
    Nat.mul_le_mul_left 28 (Nat.pow_le_pow_right (by omega) (by omega))
  unfold div column shifts transfer
  calc w * (w + 1) * (5 * (1 + m.address) + (w + 1)) + 7 * w * (w + 1) * (1 + m.address)
      = (w * (w + 1)) * (5 * (1 + m.address) + (w + 1)) +
          (w * (w + 1)) * (7 * (1 + m.address)) := by ring
    _ ≤ ((λ ^ 2) * (2 * λ ^ 2)) * (12 * λ ^ 2) +
          (λ ^ 2 * (2 * λ ^ 2)) * (7 * (2 * λ)) := by
        refine Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul h7 h2) h4)
          (Nat.mul_le_mul (Nat.mul_le_mul h7 h2) (Nat.mul_le_mul_left 7 h5))
    _ = 24 * λ ^ 6 + 28 * λ ^ 5 := by ring
    _ ≤ 24 * λ ^ 6 + 28 * λ ^ 6 := Nat.add_le_add_left h8 _
    _ = 52 * λ ^ 6 := by ring

theorem inverse_le {m : Machine} {λ : ℕ} (hw : m.word ≤ λ ^ 2) (hA : m.address ≤ λ)
    (hλ : 1 ≤ λ) (hr : m.residue ≤ λ) : inverse m ≤ 276 * λ ^ 7 := by
  have hr2 : m.residue ≤ λ ^ 2 :=
    hr.trans ((Nat.le_mul_of_pos_left λ (by omega)).trans_eq (Nat.pow_two λ).symm)
  have h := mul_le (m := m) (w := m.residue) hw hA hλ hr2
  obtain ⟨h2, -, h5⟩ := width_bounds hr2 hA hλ
  have h8 : 28 * λ ^ 4 ≤ 28 * λ ^ 7 :=
    Nat.mul_le_mul_left 24 (Nat.pow_le_pow_right (by omega) (by omega))
  unfold inverse shifts transfer
  calc 2 * m.residue * mul m m.residue +
          m.residue * (7 * m.residue * (m.residue + 1) * (1 + m.address))
      = 2 * m.residue * mul m m.residue + ((7 * m.residue) * (m.residue + 1)) * (1 + m.address) := by
        ring
    _ ≤ 2 * λ * (124 * λ ^ 6) + ((7 * λ) * (2 * λ ^ 2)) * (2 * λ) :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hr) h)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 7 hr) h2) h5)
    _ = 248 * λ ^ 7 + 28 * λ ^ 4 := by ring
    _ ≤ 248 * λ ^ 7 + 28 * λ ^ 7 := Nat.add_le_add_left h8 _
    _ = 276 * λ ^ 7 := by ring

end DyadicRank.StoredBit
