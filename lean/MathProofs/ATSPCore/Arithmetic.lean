import MathProofs.ATSPCore.Gates

/-! Two's-complement signal arithmetic. One sign bit and b low
bits are input wires. Carries are built from low to high. -/
namespace ATSPCore.Circuit
open scoped Classical

def tail (z : ℤ) (i : ℕ) := z / 2^i
def digit (z : ℤ) (i : ℕ) := tail z i % 2 = 1
def fits (z : ℤ) (b : ℕ) := -(2:ℤ)^b ≤ z ∧ z < 2^b

lemma tail_succ (z : ℤ) (i : ℕ) : tail z (i+1) = tail z i / 2 := by
  rw [tail,tail,pow_succ,Int.ediv_ediv_of_nonneg (by positivity)]

lemma sign {z : ℤ} {b i : ℕ} (h : fits z b) (le : b ≤ i) : digit z i ↔ z < 0 := by
  have e : (2:ℤ)^b ≤ 2^i := pow_le_pow_right₀ (by norm_num) le
  have lo : -1 ≤ tail z i := Int.le_ediv_of_mul_le (by positivity) (by
    have := h.1
    omega)
  have hi : tail z i < 1 := Int.ediv_lt_of_lt_mul (by positivity) (by
    have := h.2
    omega)
  have eq : tail z i < 0 ↔ z < 0 := by
    rw [tail,Int.ediv_lt_iff_lt_mul (by positivity),zero_mul]
  unfold digit
  omega

lemma complement (z : ℤ) (i : ℕ) : digit (-1-z) i ↔ ¬ digit z i := by
  have h : tail (-1-z) i = -1-tail z i := by
    induction i with
    | zero => simp [tail]
    | succ i ih => rw [tail_succ,tail_succ,ih]; omega
  unfold digit
  rw [h]
  omega

def carry (a b : ℤ) (i : ℕ) := tail a i + tail b i < tail (a+b) i

lemma carry_range (a b : ℤ) (i : ℕ) :
    tail a i + tail b i ≤ tail (a+b) i ∧ tail (a+b) i ≤ tail a i + tail b i + 1 := by
  induction i with
  | zero => simp [tail]
  | succ i ih =>
    simp only [tail_succ]
    omega

lemma carry_step (a b : ℤ) (i : ℕ) : carry a b (i+1) ↔
    (digit a i ∧ digit b i) ∨ ((digit a i ∨ digit b i) ∧ carry a b i) := by
  have := carry_range a b i
  simp only [carry,digit,tail_succ]
  omega

lemma sum_bit (a b : ℤ) (i : ℕ) : digit (a+b) i ↔
    ¬((digit a i ↔ digit b i) ↔ ¬carry a b i) := by
  have := carry_range a b i
  simp only [carry,digit]
  omega

variable {X : Type} {G : Bank X} {a b : X → ℤ} {k l n : ℕ}

/-- Any requested bit below n can be read or computed in k gates. -/
def WordBits (G : Bank X) (k n : ℕ) (a : X → ℤ) :=
  ∀ i < n, Has G k (fun x => digit (a x) i)

lemma read_signed {w : ℕ} (h : ∀ x, fits (a x) w)
    (input : ∀ i ≤ w, (fun x => digit (a x) i) ∈ G) : WordBits G 0 n a := by
  intro i _
  by_cases lo : i ≤ w
  · exact Has.input (input i lo)
  exact (Has.input (input w le_rfl)).convert fun x =>
    (sign (h x) le_rfl).trans (sign (h x) (by omega)).symm

lemma WordBits.inv (ha : WordBits G k n a) : WordBits G (k+1) n (fun x => -1-a x) :=
  fun i hi => (ha i hi).neg.convert fun x => (complement (a x) i).symm

def addCost (n k l : ℕ) := 1+n*(2*(k+l)+4)+(k+l)+3

lemma carry_gates (ha : WordBits G k n a) (hb : WordBits G l n b) (i : ℕ) (hi : i ≤ n) :
    Has G (1+i*(2*(k+l)+4)) (fun x => carry (a x) (b x) i) := by
  induction i with
  | zero => simpa [carry,tail] using Has.lit G False
  | succ i ih =>
    have u := ha i hi
    have v := hb i hi
    have g := (u.bin v And).bin ((u.bin v Or).bin (ih (by omega)) And) Or
    rw [Nat.succ_mul]
    exact (g.convert (q := fun x => carry (a x) (b x) (i+1))
      (fun x => (carry_step ..).symm)).mono (by omega)

lemma WordBits.add (ha : WordBits G k n a) (hb : WordBits G l n b) :
    WordBits G (addCost n k l) n (fun x => a x + b x) := by
  intro i hi
  have u := carry_gates ha hb i hi.le
  have g := ((ha i hi).bin (hb i hi) Iff).bin u (fun p q => ¬(p ↔ ¬q))
  apply (g.convert (q := fun x => digit (a x + b x) i) (fun _ => (sum_bit ..).symm)).mono
  unfold addCost
  have := Nat.mul_le_mul_right (2*(k+l)+4) hi.le
  omega

lemma WordBits.negative {w : ℕ} (ha : WordBits G k (w+1) a) (h : ∀ x, fits (a x) w) :
    Has G k (fun x => a x < 0) :=
  (ha w (by omega)).convert fun x => sign (h x) le_rfl

end ATSPCore.Circuit
