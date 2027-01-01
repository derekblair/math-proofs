import HasseWordRoutines
import HasseDivideDigit

/-! Signed integers as fixed-width two's complement words, least
significant bit first. Addition, subtraction, negation and the existing
multiplication pass are exact modulo the width, so every word they
return is the encoding of the exact integer result. Decoding is exact in
the symmetric range, and the most significant bit is the sign. -/
namespace HasseCounting.Stack

/-- The low `w` binary digits of `m`, least significant first. -/
def bits : ℕ → ℕ → List Bool
  | 0, _ => []
  | w+1, m => (m % 2 == 1) :: bits w (m / 2)

theorem bits_length (w m : ℕ) : (bits w m).length = w := by
  induction w generalizing m with
  | zero => rfl
  | succ w ih => simp [bits,ih]

theorem bit_mod_two (m : ℕ) : bit (m % 2 == 1) = m % 2 := by
  rcases Nat.mod_two_eq_zero_or_one m with h|h <;> simp [h,bit]

theorem value_bits (w m : ℕ) : value (bits w m) = m % 2^w := by
  induction w generalizing m with
  | zero => simp [bits,value,Nat.mod_one]
  | succ w ih =>
    rw [bits,value,ih,bit_mod_two,pow_succ',Nat.mod_mul]

theorem bits_value (x : List Bool) : bits x.length (value x) = x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    have hb : bit b ≤ 1 := by cases b <;> decide
    have h2 : (bit b + 2*value x) % 2 = bit b := by omega
    have h3 : (bit b + 2*value x) / 2 = value x := by omega
    rw [List.length_cons,bits,value,h2,h3,ih]
    cases b <;> rfl

theorem word_ext {x y : List Bool} (hl : x.length = y.length) (hv : value x = value y) :
    x = y := by
  rw [← bits_value x,← bits_value y,hl,hv]

theorem word_lt' (x : List Bool) : value x < 2^x.length := by
  induction x with
  | nil => simp [value]
  | cons b x ih =>
    have : bit b ≤ 1 := by cases b <;> decide
    rw [value,List.length_cons,pow_succ']
    omega

/-- The two's complement word of width `w`. -/
def enc (w : ℕ) (a : ℤ) : List Bool := bits w (a % 2^w).toNat

theorem enc_length (w : ℕ) (a : ℤ) : (enc w a).length = w := bits_length _ _

theorem value_enc (w : ℕ) (a : ℤ) : (value (enc w a) : ℤ) = a % 2^w := by
  have pos : (0:ℤ) < 2^w := by positivity
  have nn := Int.emod_nonneg a pos.ne'
  have lt := Int.emod_lt_of_pos a pos
  rw [enc,value_bits]
  have e : (a % 2^w).toNat < 2^w := by
    have := Int.toNat_lt_toNat (show (2:ℤ)^w > 0 from pos) |>.mpr lt
    simpa using this
  rw [Nat.mod_eq_of_lt e,Int.toNat_of_nonneg nn]

/-- A word of width `w` whose value is congruent to `a` is its encoding. -/
theorem enc_of_mod {w : ℕ} {a : ℤ} {x : List Bool} (hl : x.length = w)
    (hm : (value x : ℤ) % 2^w = a % 2^w) : x = enc w a := by
  apply word_ext (by rw [hl,enc_length])
  have lt := word_lt' x
  rw [hl] at lt
  have pos : (0:ℤ) < 2^w := by positivity
  have e1 : (value x : ℤ) % 2^w = value x :=
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast lt)
  have := value_enc w a
  omega

theorem enc_value (x : List Bool) : enc x.length (value x) = x :=
  (enc_of_mod rfl rfl).symm

/-- The signed reading: the bottom bit weighs minus the full range. -/
def sval (x : List Bool) : ℤ := value x - 2^x.length * bit (x.getLastD false)

theorem value_snoc (x : List Bool) (b : Bool) :
    value (x ++ [b]) = value x + 2^x.length * bit b := by
  induction x with
  | nil => simp [value]
  | cons a x ih =>
    rw [List.cons_append,value,ih,value,List.length_cons,pow_succ']
    ring

theorem top_bits (w m : ℕ) :
    (bits (w+1) m).getLastD false = decide (2^w ≤ m % 2^(w+1)) := by
  have len : (bits (w+1) m).length = w+1 := bits_length _ _
  have v := value_bits (w+1) m
  generalize bits (w+1) m = x at len v ⊢
  have ne : x ≠ [] := by rintro rfl; simp at len
  obtain ⟨y,b,rfl⟩ : ∃ y b, x = y ++ [b] :=
    ⟨x.dropLast,x.getLast ne,(List.dropLast_append_getLast ne).symm⟩
  have ly : y.length = w := by simpa using len
  rw [value_snoc,ly] at v
  have lt := word_lt' y
  rw [ly] at lt
  rw [List.getLastD_concat]
  cases b <;> simp [bit] at v ⊢ <;> omega

theorem sval_enc {w : ℕ} {a : ℤ} (lo : -2^w ≤ a) (hi : a < 2^w) : sval (enc (w+1) a) = a := by
  have len := enc_length (w+1) a
  have v := value_enc (w+1) a
  have top : (enc (w+1) a).getLastD false = decide (2^w ≤ (a % 2^(w+1)).toNat % 2^(w+1)) :=
    top_bits w _
  have pos : (0:ℤ) < 2^(w+1) := by positivity
  have nn := Int.emod_nonneg a pos.ne'
  have p2 : (2:ℤ)^(w+1) = 2*2^w := by ring
  have small : (a % 2^(w+1)).toNat < 2^(w+1) := by
    have := Int.emod_lt_of_pos a pos
    have := Int.toNat_lt_toNat pos |>.mpr this
    simpa using this
  rw [Nat.mod_eq_of_lt small] at top
  unfold sval
  rw [len,top]
  have cast : ((a % 2^(w+1)).toNat : ℤ) = a % 2^(w+1) := Int.toNat_of_nonneg nn
  by_cases neg : a < 0
  · have r : a % 2^(w+1) = a + 2^(w+1) := by
      rw [Int.emod_eq_add_self_emod]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have t : 2^w ≤ (a % 2^(w+1)).toNat := by
      have : ((2^w : ℕ) : ℤ) ≤ ((a % 2^(w+1)).toNat : ℤ) := by
        rw [cast,r]; push_cast; omega
      exact_mod_cast this
    simp only [decide_eq_true t,bit]
    push_cast
    omega
  · have r : a % 2^(w+1) = a := Int.emod_eq_of_lt (by omega) (by omega)
    have t : ¬ 2^w ≤ (a % 2^(w+1)).toNat := by
      intro g
      have : ((2^w : ℕ) : ℤ) ≤ ((a % 2^(w+1)).toNat : ℤ) := by exact_mod_cast g
      rw [cast,r] at this
      push_cast at this
      omega
    simp only [decide_eq_false t,bit]
    push_cast
    omega

/-- The sign of an encoded integer is its most significant bit. -/
theorem sign_enc {w : ℕ} {a : ℤ} (lo : -2^w ≤ a) (hi : a < 2^w) :
    (enc (w+1) a).getLastD false = decide (a < 0) := by
  have s := sval_enc lo hi
  have len := enc_length (w+1) a
  have lt := word_lt' (enc (w+1) a)
  rw [len] at lt
  unfold sval at s
  rw [len] at s
  have p2 : (2:ℤ)^(w+1) = 2*2^w := by ring
  cases h : (enc (w+1) a).getLastD false <;> simp only [h,bit] at s
  · have : (0:ℤ) ≤ value (enc (w+1) a) := by positivity
    simp only [Bool.false_eq,decide_eq_false_iff_not,not_lt]
    push_cast at s
    omega
  · have : (value (enc (w+1) a) : ℤ) < 2^(w+1) := by exact_mod_cast lt
    simp only [Bool.true_eq,decide_eq_true_eq]
    push_cast at s
    omega

/-! ### Transducer steps -/

namespace Routines

/-- A ripple-carry pass on the first input and an image of the second. -/
def ripple (g : Bool → Bool) : Bool → Bool → Bool → Bool × Option Bool :=
  fun c a b => (carry a (g b) c,some (sumBit a (g b) c))

/-- Ripple-carry addition. -/
abbrev addStep := ripple id

/-- Ripple subtraction: add the complement with an initial carry. -/
abbrev subStep := ripple (!·)

/-- Negation: complement and add the initial carry. -/
def negStep : Bool → Bool → Bool × Option Bool :=
  fun c a => (carry (!a) false c,some (sumBit (!a) false c))

theorem runZip_ripple (g : Bool → Bool) (c : Bool) (x y : List Bool)
    (h : x.length = y.length) :
    let r := runZip (ripple g) c x y
    r.2.length = x.length ∧
      value r.2 + 2^x.length * bit r.1 = value x + value (y.map g) + bit c := by
  induction x generalizing y c with
  | nil =>
    have : y = [] := by simpa using h.symm
    subst y
    simp [runZip,value]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      obtain ⟨l,v⟩ := ih (carry a (g b) c) y (by simpa using h)
      have fa := full_adder a (g b) c
      simp only [runZip,ripple,Option.toList_some,List.singleton_append,List.length_cons,value,
        List.map_cons] at l v ⊢
      refine ⟨by rw [l],?_⟩
      rw [pow_succ']
      nlinarith

theorem runMap_neg (c : Bool) (x : List Bool) :
    let r := runMap negStep c x
    r.2.length = x.length ∧
      value r.2 + 2^x.length * bit r.1 = value (x.map (!·)) + bit c := by
  induction x generalizing c with
  | nil => simp [runMap,value]
  | cons a x ih =>
    obtain ⟨l,v⟩ := ih (carry (!a) false c)
    have fa := full_adder (!a) false c
    simp only [runMap,negStep,Option.toList_some,List.singleton_append,List.length_cons,value,
      List.map_cons] at l v ⊢
    refine ⟨by rw [l],?_⟩
    rw [pow_succ']
    have z : bit false = 0 := rfl
    nlinarith

theorem complement_int (y : List Bool) :
    (value (y.map (!·)) : ℤ) = 2^y.length - 1 - value y := by
  have := Div.complement y
  have c : ((value (y.map (!·)) + value y + 1 : ℕ) : ℤ) = ((2^y.length : ℕ) : ℤ) := by
    exact_mod_cast this
  push_cast at c
  omega

theorem emod_shift {M x y : ℤ} (k : ℤ) (h : x = y + M * k) : x % M = y % M := by
  rw [h,Int.add_mul_emod_self_left]

theorem add_enc (w : ℕ) (a b : ℤ) :
    (runZip addStep false (enc w a) (enc w b)).2 = enc w (a + b) := by
  obtain ⟨l,v⟩ := runZip_ripple id false (enc w a) (enc w b) (by simp [enc_length])
  rw [enc_length] at l v
  rw [List.map_id] at v
  apply enc_of_mod l
  set r := runZip (ripple id) false (enc w a) (enc w b)
  have vi : (value r.2 : ℤ) + 2^w * (bit r.1 : ℤ) = value (enc w a) + value (enc w b) + bit false := by
    exact_mod_cast v
  rw [value_enc,value_enc,show (bit false : ℤ) = 0 from rfl] at vi
  rw [emod_shift (-(bit r.1 : ℤ)) (show (value r.2 : ℤ) = (a % 2^w + b % 2^w) + 2^w * -(bit r.1 : ℤ)
    by linarith)]
  exact (Int.add_emod a b _).symm

theorem sub_enc (w : ℕ) (a b : ℤ) :
    (runZip subStep true (enc w a) (enc w b)).2 = enc w (a - b) := by
  obtain ⟨l,v⟩ := runZip_ripple (!·) true (enc w a) (enc w b) (by simp [enc_length])
  rw [enc_length] at l v
  apply enc_of_mod l
  set r := runZip (ripple (!·)) true (enc w a) (enc w b)
  have vi : (value r.2 : ℤ) + 2^w * (bit r.1 : ℤ) =
      value (enc w a) + value ((enc w b).map (!·)) + bit true := by
    exact_mod_cast v
  rw [complement_int,enc_length,value_enc,value_enc,show (bit true : ℤ) = 1 from rfl] at vi
  rw [emod_shift (1 - (bit r.1 : ℤ)) (show (value r.2 : ℤ) = (a % 2^w - b % 2^w) +
    2^w * (1 - (bit r.1 : ℤ)) by linarith)]
  exact (Int.sub_emod a b _).symm

theorem neg_enc (w : ℕ) (a : ℤ) : (runMap negStep true (enc w a)).2 = enc w (-a) := by
  obtain ⟨l,v⟩ := runMap_neg true (enc w a)
  rw [enc_length] at l v
  apply enc_of_mod l
  set r := runMap negStep true (enc w a)
  have vi : (value r.2 : ℤ) + 2^w * (bit r.1 : ℤ) = value ((enc w a).map (!·)) + bit true := by
    exact_mod_cast v
  rw [complement_int,enc_length,value_enc,show (bit true : ℤ) = 1 from rfl] at vi
  rw [emod_shift (1 - (bit r.1 : ℤ)) (show (value r.2 : ℤ) = -(a % 2^w) +
    2^w * (1 - (bit r.1 : ℤ)) by linarith)]
  exact Int.ModEq.neg (Int.emod_emod_of_dvd a dvd_rfl)

end Routines

/-- The multiplication pass returns the encoded product when the multiplier
is the reversed encoding and the accumulator starts at zero. -/
theorem product_enc (w : ℕ) (a b : ℤ) :
    product (enc w a).reverse (enc w b) (List.replicate w false) = enc w (a * b) := by
  obtain ⟨l,q,e⟩ := product_spec (enc w a).reverse (enc w b) (List.replicate w false)
    (by simp [enc_length])
  rw [enc_length] at l e
  rw [List.reverse_reverse,zero_word,Nat.mul_zero,Nat.add_zero] at e
  apply enc_of_mod l
  set r := product (enc w a).reverse (enc w b) (List.replicate w false)
  have ei : (value (enc w a) : ℤ) * value (enc w b) = value r + 2^w * (q : ℤ) := by
    exact_mod_cast e
  rw [value_enc,value_enc] at ei
  rw [Routines.emod_shift (-(q : ℤ)) (show (value r : ℤ) = (a % 2^w) * (b % 2^w) + 2^w * -(q : ℤ)
    by linarith)]
  exact (Int.mul_emod a b _).symm

end HasseCounting.Stack
