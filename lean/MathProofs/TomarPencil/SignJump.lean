import MathProofs.TomarPencil.SignFrame

/-! The action on the 16 free signs is affine over the binary field.
Split the word at eight bits so that each generator needs just two
small lookup tables. -/
namespace TomarPencil.Uniform.Sign
open Finset Mixed Cover

def join (a b : Paint) : Paint := fun p d => a p d ^^ b p d

theorem decode_xor (v w) : decode (v ^^^ w) = join (decode v) (decode w) := by
  funext p d
  simp only [decode,join,Nat.testBit_xor]
  split <;> rfl

theorem norm_join (a b : Paint) : norm (join a b) = join (norm a) (norm b) := by
  have t : ∀ i j x y : Bool, ((i ^^ j) ^^ (x ^^ y)) = ((i ^^ x) ^^ (j ^^ y)) := by decide
  have u (p d) : yflip (join a b) p d = (yflip a p d ^^ yflip b p d) := t _ _ _ _
  have v (p d) : eraseTop (join a b) p d = (eraseTop a p d ^^ eraseTop b p d) := by
    unfold eraseTop; rw [u,u]; exact t _ _ _ _
  funext p d
  change norm (join a b) p d = (norm a p d ^^ norm b p d)
  simp only [norm,v]
  split
  · rfl
  exact t _ _ _ _

theorem encode_bit (a : Paint) (i) :
    (encode a).testBit i = (decide (i < 16) && norm a (fromBit i).1 (fromBit i).2) := by
  rw [Bool.eq_iff_iff,encode,bitPattern,listed,List.mem_filter,List.mem_range,
    Bool.and_eq_true,decide_eq_true_eq]

theorem encode_join (a b) : encode (join a b) = encode a ^^^ encode b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,encode_bit,encode_bit,encode_bit,norm_join,join]
  cases decide (i < 16) <;> rfl

def jump (g : Frame) (w : ℕ) :=
  encode (g.signs (decode (w%256))) ^^^ encode (g.change (decode (w/256*256)))

theorem jump_eq (g : Frame) (w) : jump g w = encode (g.signs (decode w)) := by
  have e : w%256 ^^^ (w/256*256) = w := by
    change w%2^8 ^^^ (w/2^8*2^8) = w
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor,Nat.testBit_mod_two_pow,Nat.testBit_mul_two_pow,Nat.testBit_div_two_pow]
    by_cases h : i < 8
    · simp [h,Nat.not_le.mpr h]
    simp [h,Nat.le_of_not_lt h,Nat.sub_add_cancel (Nat.le_of_not_lt h)]
  unfold jump
  rw [← encode_join]
  congr 1
  conv => rhs; rw [← e,decode_xor]
  funext p d
  simp only [Frame.signs,Frame.change,join]
  exact (by decide : ∀ a b c : Bool, (a ^^ c ^^ b) = (a ^^ b ^^ c)) _ _ _

theorem Possible.move {S} (h : Possible S) {g} (a : Frame.Ok g) :
    Possible (decode (jump g (encode S))) := by
  rw [jump_eq,decode_encode,decode_encode]
  exact (Frame.possible a h.normed).normed

end TomarPencil.Uniform.Sign
