import HasseColumnActions
import HasseGridBitCount

/-! Count occurrences of a particular forward action word by intersecting
three masks. Apply the same result to the reversed saved words for the
return scan. The instruction positions need never be listed. -/
namespace HasseCounting.Stack.Replay.Columns
open Minor HasseVertexCoverFPT
set_option maxHeartbeats 1500000

def plane (a : Bool) (xs : List Bool) := value (xs.map (· == a))

def intersection (b d v : Bool) (y z r : List Bool) :=
  (plane b y &&& plane d z) &&& plane v r

private theorem low (a b : Bool) (xs : List Bool) :
    plane a (b :: xs) % 2^1 = bit (b == a) := by
  have small : bit (b == a) < 2 := by cases (b == a) <;> decide
  rw [plane,List.map_cons,value,pow_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]

private theorem high (a b : Bool) (xs : List Bool) :
    plane a (b :: xs) / 2^1 = plane a xs := by
  have small : bit (b == a) < 2 := by cases (b == a) <;> decide
  rw [plane,List.map_cons,value,pow_one,Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt small,zero_add,plane]

private theorem matching : ∀ a c e b d v : Bool,
    ((bit (a == b) &&& bit (c == d)) &&& bit (e == v)) =
      if cell a c e = cell b d v then 1 else 0 := by decide

private theorem frequency (b d v : Bool) (y z r : List Bool)
    (hz : z.length = y.length) (hr : r.length = y.length) :
    ones (intersection b d v y z r) =
      ((forward y z r).filter (· == cell b d v)).length := by
  induction y generalizing z r with
  | nil =>
    have ez : z = [] := by simpa using hz
    have er : r = [] := by simpa using hr
    subst z
    subst r
    have empty : intersection b d v [] [] [] = 0 := by simp [intersection,plane,value]
    rw [empty]
    simp [ones,encodeCount,forward]
  | cons a y ih =>
    cases z with
    | nil => simp at hz
    | cons c z =>
      cases r with
      | nil => simp at hr
      | cons e r =>
        have tail := ih z r (by simpa using hz) (by simpa using hr)
        rw [split_bits _ 1,intersection,Nat.and_mod_two_pow,Nat.and_mod_two_pow,
          low,low,low,matching,Nat.and_div_two_pow,Nat.and_div_two_pow,high,high,high]
        unfold intersection at tail
        rw [tail,forward]
        simp only [List.filter_cons,beq_iff_eq]
        by_cases same : cell a c e = cell b d v
        · rw [ite_eq_left same,ite_eq_left same,one_bit,List.length_cons,Nat.add_comm]
        · have zero : ones 0 = 0 := by simp [ones,encodeCount]
          rw [ite_eq_right same,ite_eq_right same,zero,zero_add]

def maskCount (b d v : Bool) (y z r : List Bool) :=
  ParallelBits.count ((y.length+31)/32) (intersection b d v y z r)

theorem maskCount_eq (b d v : Bool) (y z r : List Bool)
    (hz : z.length = y.length) (hr : r.length = y.length) :
    maskCount b d v y z r = ((forward y z r).filter (· == cell b d v)).length := by
  rw [maskCount,ParallelBits.count_eq,frequency b d v y z r hz hr]

end HasseCounting.Stack.Replay.Columns
