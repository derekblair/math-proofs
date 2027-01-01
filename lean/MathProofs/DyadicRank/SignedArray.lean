import MathProofs.DyadicRank.FlatWords

/-! Offset coding with a fixed number of bits per integer entry.
No further graph reads are needed to change the coefficient field. -/
noncomputable section
namespace DyadicRank.Cache
open Arena

def bias (b : ℕ) (z : ℤ) := narrow (b+1) (z + (2^b : ℕ)).toNat
def readInt {b : ℕ} (u : Word (b+1)) : ℤ := (u.val : ℤ) - (2^b : ℕ)

theorem bias_ok (b : ℕ) (z : ℤ) (h : |z| < ((2^b : ℕ) : ℤ)) :
    readInt (bias b z) = z := by
  obtain ⟨ha,hb⟩ := abs_lt.mp h
  have ht : (z + (2^b : ℕ)).toNat < 2^(b+1) := by rw [pow_succ]; omega
  rw [readInt,bias,narrow_ok _ _ ht]
  omega

variable {I J : Type} [Fintype I] [Fintype J]

def saveInts (b : ℕ) (m : Matrix I J ℤ) : Words (b+1) :=
  Array.ofFn fun k => bias b (Function.uncurry m ((index I J).symm k))

def readInts (I J : Type) [Fintype I] [Fintype J] {b : ℕ}
    (a : Words (b+1)) : Matrix I J ℤ :=
  Matrix.of fun i j => readInt (a[((index I J) (i,j)).val]?.getD (bias b 0))

theorem save_size (b : ℕ) (m : Matrix I J ℤ) :
    (saveInts b m).size = Fintype.card I * Fintype.card J := by
  simp [saveInts]

theorem read_save (b : ℕ) (m : Matrix I J ℤ) (h : ∀ i j, |m i j| < ((2^b : ℕ) : ℤ)) :
    readInts I J (saveInts b m) = m := by
  ext i j
  simp only [readInts,Matrix.of_apply,saveInts,Array.getElem?_ofFn,
    dite_eq_left ((index I J) (i,j)).isLt,Option.getD_some,Fin.eta,Equiv.symm_apply_apply]
  exact bias_ok b (m i j) (h i j)

end DyadicRank.Cache
