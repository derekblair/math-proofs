import MathProofs.DyadicRank.Packing
import MathProofs.DyadicRank.Bits

/-! A variable shift on n wires. Each level chooses between the input
and one fixed wiring, using n bit selectors. The selector counts and
the full-adder counts are separate. -/
namespace DyadicRank.Barrel
open Arena
variable {n a : ℕ}

def stages (wire : ℕ → Word n → Word n) : ℕ → ℕ → ℕ → Word n → Word n × ℕ
  | 0, _, _, x => (x,0)
  | j+1, s, d, x =>
    let z := stages wire j (2*s) (d/2) (if d%2 = 0 then x else wire s x)
    (z.1,z.2+n)

theorem stages_spec (wire : ℕ → Word n → Word n)
    (hz : ∀ x, wire 0 x = x) (ha : ∀ s t x, wire t (wire s x) = wire (s+t) x)
    (j s d : ℕ) (x : Word n) (hd : d < 2^j) :
    stages wire j s d x = (wire (s*d) x,n*j) := by
  induction j generalizing s d x with
  | zero =>
    rw [pow_zero] at hd
    simp only [stages,show d = 0 by omega,mul_zero,hz]
  | succ j ih =>
    rw [pow_succ] at hd
    have hl : d/2 < 2^j := by omega
    simp only [stages,ih (2*s) (d/2) (if d%2 = 0 then x else wire s x) hl,Nat.mul_succ n]
    by_cases h : d%2 = 0
    · have he : 2*s*(d/2) = s*d := by
        calc
          _ = s*(2*(d/2)) := by ring
          _ = _ := by rw [show 2*(d/2) = d by omega]
      simp only [ite_eq_left h,he]
    · have he : s+2*s*(d/2) = s*d := by
        calc
          _ = s*(1+2*(d/2)) := by ring
          _ = _ := by rw [show 1+2*(d/2) = d by omega]
      simp only [ite_eq_right h,ha,he]

def up (s : ℕ) (x : Word n) := narrow n (2^s*x.val)
def down (s : ℕ) (x : Word n) := narrow n (x.val / 2^s)

theorem up_spec (d : Word a) (x : Word n) :
    stages up a 1 d.val x = (narrow n (2^d.val*x.val),n*a) := by
  have hz (y : Word n) : up 0 y = y := by
    apply Fin.ext
    simp only [up,pow_zero,one_mul,narrow_ok _ _ y.isLt]
  have ha (s t : ℕ) (y : Word n) : up t (up s y) = up (s+t) y := by
    apply Fin.ext
    change 2^t * ((2^s*y.val) % 2^n) % 2^n = 2^(s+t)*y.val % 2^n
    rw [Nat.add_comm s t,pow_add,Nat.mul_assoc]
    exact (Nat.mod_modEq (2^s*y.val) (2^n)).mul_left (2^t)
  simpa only [one_mul,up] using stages_spec up hz ha a 1 d.val x d.isLt

theorem down_val (s : ℕ) (x : Word n) : (down s x).val = x.val / 2^s :=
  narrow_ok _ _ ((Nat.div_le_self _ _).trans_lt x.isLt)

theorem down_spec (d : Word a) (x : Word n) :
    stages down a 1 d.val x = (down d.val x,n*a) := by
  have hz (y : Word n) : down 0 y = y := by
    apply Fin.ext
    rw [down_val,pow_zero,Nat.div_one]
  have ha (s t : ℕ) (y : Word n) : down t (down s y) = down (s+t) y := by
    apply Fin.ext
    rw [down_val,down_val,down_val,Nat.div_div_eq_div_mul,pow_add]
  rw [stages_spec down hz ha a 1 d.val x d.isLt,one_mul]

/-- Subtraction uses the low wires of one ripple addition. -/
def subtractWord (n x y : ℕ) :=
  let z := Bits.adc n x (2^n-1-y) 1
  (narrow n z.1,z.2)

theorem subtractWord_spec {x y : ℕ} (hx : x < 2^n) (hy : y ≤ x) :
    subtractWord n x y = (narrow n (x-y),n) := by
  have he : x+(2^n-1-y)+1 = x-y+2^n := by omega
  rw [subtractWord,Bits.adc_spec n x (2^n-1-y) 1 hx (by omega) (by decide),he]
  exact Prod.ext (Fin.ext (Nat.add_mod_right _ _)) rfl

/-- Return the low part and the high part, then selectors and columns.
Both shift networks have the whole port width. -/
def cut (n : ℕ) (d : Word a) (x : ℕ) :=
  let r := stages down a 1 d.val (narrow n x)
  let h := stages up a 1 d.val r.1
  let l := subtractWord n x h.1.val
  ((l.1.val,r.1.val),r.2+h.2,l.2)

theorem cut_spec (d : Word a) {x : ℕ} (hx : x < 2^n) :
    cut n d x = ((x % 2^d.val,x / 2^d.val),2*(n*a),n) := by
  have hm := Nat.mul_div_le x (2^d.val)
  have he : x - 2^d.val*(x / 2^d.val) = x % 2^d.val := by
    have := Nat.div_add_mod x (2^d.val)
    omega
  have hl : x % 2^d.val < 2^n := (Nat.mod_le _ _).trans_lt hx
  simp only [cut,down_spec,up_spec,down_val,narrow_ok _ _ hx,
    narrow_ok _ _ (hm.trans_lt hx),subtractWord_spec hx hm,he,narrow_ok _ _ hl,two_mul]

/-- Combine disjoint fields. The caller proves the combined value fits. -/
def paste (n : ℕ) (d : Word a) (x y : ℕ) :=
  let h := stages up a 1 d.val (narrow n y)
  let z := Bits.adc n x h.1.val 0
  ((narrow n z.1).val,h.2,z.2)

theorem paste_spec (d : Word a) {x y : ℕ} (h : x + 2^d.val*y < 2^n) :
    paste n d x y = (x + 2^d.val*y,n*a,n) := by
  have hh : 2^d.val*y < 2^n := by omega
  have hy : y < 2^n := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^d.val)).trans_lt hh
  simp only [paste,up_spec,narrow_ok _ _ hy,narrow_ok _ _ hh,
    Bits.adc_spec n x (2^d.val*y) 0 (by omega) hh (by decide),Nat.add_zero,narrow_ok _ _ h]

end DyadicRank.Barrel
