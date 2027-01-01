import HasseWords

/-! Fixed-width binary multiplication. Consume the multiplier
most significant bit first. In a single pass double the accumulator
and add either the multiplicand or zero, retaining the low bits.
The discarded part is always an integer multiple of the modulus. -/
namespace HasseCounting.Stack

def digitPass (e : Bool) : Bool → Bool → List Bool → List Bool → List Bool
  | a,c,b :: y,d :: z =>
      sumBit a (e && b) c :: digitPass e d (carry a (e && b) c) y z
  | _,_,_,_ => []

theorem bit_and (e b : Bool) : bit (e && b) = bit e * bit b := by
  cases e <;> cases b <;> decide

theorem digit_spec (e a c : Bool) (y z : List Bool) (h : z.length = y.length) :
    (digitPass e a c y z).length = y.length ∧
      ∃ q : ℕ, bit a + bit e * value y + bit c + 2*value z =
        value (digitPass e a c y z) + 2^y.length*q := by
  induction y generalizing z a c with
  | nil =>
    have : z = [] := by simpa using h
    subst z
    exact ⟨rfl,bit a+bit c,by simp [digitPass,value]⟩
  | cons b y ih =>
    cases z with
    | nil => simp at h
    | cons d z =>
      obtain ⟨sz,q,hq⟩ := ih d (carry a (e && b) c) z (by simpa using h)
      refine ⟨by simp only [digitPass,List.length_cons,sz],q,?_⟩
      simp only [digitPass,List.length_cons,value,pow_succ',Nat.mul_assoc]
      have add := full_adder a (e && b) c
      rw [bit_and] at add
      rw [Nat.mul_add (bit e),Nat.mul_left_comm (bit e) 2]
      omega

def digit (e : Bool) (y z : List Bool) := digitPass e false false y z

theorem digit_step (e : Bool) (y z : List Bool) (h : z.length = y.length) :
    (digit e y z).length = y.length ∧
      ∃ q : ℕ, bit e * value y + 2*value z = value (digit e y z) + 2^y.length*q := by
  simpa only [digit,show bit false = 0 from rfl,zero_add,add_zero] using
    digit_spec e false false y z h

theorem value_append (u v : List Bool) : value (u ++ v) = value u + 2^u.length * value v := by
  induction u with
  | nil => simp [value]
  | cons b u ih =>
    rw [List.cons_append,value,ih,value,List.length_cons,pow_succ']
    ring

def product (x y z : List Bool) : List Bool := x.foldl (fun w e => digit e y w) z

theorem product_spec (x y z : List Bool) (h : z.length = y.length) :
    (product x y z).length = y.length ∧
      ∃ q : ℕ, value x.reverse * value y + 2^x.length * value z =
        value (product x y z) + 2^y.length*q := by
  induction x generalizing z with
  | nil => exact ⟨h,0,by simp [product,value]⟩
  | cons e x ih =>
    obtain ⟨hs,a,ha⟩ := digit_step e y z h
    obtain ⟨sz,b,hb⟩ := ih _ hs
    refine ⟨sz,b+2^x.length*a,?_⟩
    change _ = value (product x y (digit e y z)) + _
    rw [List.reverse_cons,value_append,List.length_reverse,List.length_cons,pow_succ]
    have t : value [e] = bit e := by simp [value]
    rw [t]
    calc
      _ = value x.reverse * value y + 2^x.length * (bit e * value y + 2*value z) := by ring
      _ = value x.reverse * value y + 2^x.length * value (digit e y z) +
          2^x.length * (2^y.length * a) := by rw [ha,Nat.mul_add,Nat.add_assoc]
      _ = _ := by rw [hb]; ring

theorem zero_word (n : ℕ) : value (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,value,bit,ih]

theorem product_exact (x y : List Bool)
    (h : value x.reverse * value y < 2^y.length) :
    value (product x y (List.replicate y.length false)) = value x.reverse * value y := by
  obtain ⟨_,q,g⟩ := product_spec x y (List.replicate y.length false) (by simp)
  rw [zero_word,Nat.mul_zero,Nat.add_zero] at g
  cases q with
  | zero => simpa using g.symm
  | succ q =>
    rw [Nat.mul_succ] at g
    omega

end HasseCounting.Stack
