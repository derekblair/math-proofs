import MathProofs.TomarPencil.SignCheck

/-! Canonical representatives for signs modulo independent reversals
at sites and lines. First make direction zero positive, then the
three sites on the first vertical, then the two remaining tree edges. -/
namespace TomarPencil.Uniform.Sign
open Finset Mixed Cover

def yflip (S : Paint) (p : Cell) (d : Col) := S p d ^^ S p 0

def eraseTop (S : Paint) (p : Cell) (d : Col) :=
  yflip S p d ^^ yflip S (0,form d p) d

def norm (S : Paint) (p : Cell) (d : Col) :=
  if d = 0 then false else eraseTop S p d ^^ eraseTop S (p.1,0) 1

def live (p : Cell) (d : Col) := p.1 ≠ 0 ∧ d ≠ 0 ∧ (p.2 ≠ 0 ∨ d ≠ 1)
instance (p d) : Decidable (live p d) := by unfold live; infer_instance

def place (p : Cell) (d : Col) := 8*(p.1.val-1)+3*p.2.val+d.val-2

def fromBit (i : ℕ) : Cell × Col :=
  ((modI (1+i/8),modI ((i%8+1)/3)),⟨(i%8+1)%3+1,by omega⟩)

def decode (w : ℕ) : Paint := fun p d =>
  if live p d then w.testBit (place p d) else false

def encode (S : Paint) :=
  bitPattern (fun i => norm S (fromBit i).1 (fromBit i).2) 16

theorem encode_lt (S) : encode S < 65536 := by
  change _ < 2^16
  apply Nat.lt_pow_two_of_testBit
  intro i b
  rw [Bool.eq_false_iff,ne_eq,encode,bitPattern,listed,List.mem_filter,List.mem_range]
  exact fun h => Nat.not_lt.mpr b h.1

theorem dead {p d} (h : ¬ live p d) (S) : norm S p d = false := by
  by_cases e : d = 0
  · simp [norm,e]
  by_cases a : p.1 = 0
  · have g : ∀ p : Cell, p.1 = 0 → ∀ d, d ≠ 0 → (0,form d p) = p := by decide
    have w (x : Cell) (b : x.1 = 0) (i) (t : i ≠ 0) : eraseTop S x i = false := by
      rw [eraseTop,g x b i t,Bool.xor_self]
    simp only [norm,ite_eq_right e,w p a d e,w (p.1,0) a 1 (by decide),Bool.xor_self]
  have u : p.2 = 0 ∧ d = 1 := by
    unfold live at h; simp only [a,e,ne_eq,not_false_eq_true,true_and,not_or,not_not] at h
    exact h
  have v : (p.1,0) = p := Prod.ext rfl u.1.symm
  simp [norm,u.2,v]

theorem decode_encode (S) : decode (encode S) = norm S := by
  funext p d
  rw [decode]
  split
  next h =>
    have a : ∀ p d, live p d → place p d < 16 ∧ fromBit (place p d) = (p,d) := by decide
    rw [encode,bit_pattern (a _ _ h).1,(a _ _ h).2]
  next h => exact (dead h S).symm

end TomarPencil.Uniform.Sign
