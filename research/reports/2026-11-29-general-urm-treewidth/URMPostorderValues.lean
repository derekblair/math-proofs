import URMPostorderGates
import URMPostorderFiles

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMChoice Finset
variable {b d w c : ℕ}

abbrev Mass (d c : ℕ) := Fin (d+1) → BitVec (c+1)
abbrev Data (d w c : ℕ) := BitVec (w+1) × Mass d c

noncomputable def load (d w c : ℕ) (x : Value Poly) : Data d w c :=
  (x.1, fun i => (x.2.coeff i.val : BitVec (c+1)))

def atIndex (p : Mass d c) (i : ℕ) : BitVec (c+1) :=
  if h : i < d+1 then p ⟨i,h⟩ else 0

/-- All products and all partial sums are modular. Each summand
pays for one schoolbook product and one full-width addition. -/
def column (x y : Mass d c) (i : Fin (d+1)) : Block (BitVec (c+1)) :=
  let term := fun j : ℕ × ℕ => stages (atIndex x j.1) (atIndex y j.2) c
  ⟨∑ j ∈ antidiagonal i.val, (term j).bits,
    ∑ j ∈ antidiagonal i.val, ((term j).gates + 7*(c+1))⟩

def multiply (x y : Data d w c) : Block (Data d w c) :=
  let a := ripple x.1 y.1
  let p := column x.2 y.2
  ⟨(a.bits, fun i => (p i).bits), a.gates + ∑ i, (p i).gates⟩

theorem multiply_load (d w c : ℕ) (x y : Value Poly) :
    (multiply (load d w c x) (load d w c y)).bits = load d w c (times x y) := by
  apply Prod.ext
  · simp only [multiply, ripple_bits, load, times, Int.cast_add]
  · funext i
    simp only [multiply, column, load, times, Polynomial.coeff_mul, Int.cast_sum]
    apply sum_congr rfl
    intro j hj
    have e : j.1 + j.2 = i.val := mem_antidiagonal.mp hj
    simp only [stages_full, atIndex, dite_eq_left (show j.1 < d+1 by omega),
      dite_eq_left (show j.2 < d+1 by omega), Int.cast_mul]

def mulFee (d w c : ℕ) :=
  7*(w+1) + (d+1)*((d+1)*((c+1) + c*(8*(c+1)) + 7*(c+1)))

theorem multiply_le (x y : Data d w c) : (multiply x y).gates ≤ mulFee d w c := by
  unfold multiply mulFee
  refine Nat.add_le_add_left ?_ _
  let k := (c+1) + c*(8*(c+1)) + 7*(c+1)
  have each (i : Fin (d+1)) : (column x.2 y.2 i).gates ≤ (d+1)*k := by
    simp only [column, (stages_eq _ _ _).2, sum_const, smul_eq_mul, Nat.card_antidiagonal]
    exact Nat.mul_le_mul_right k i.isLt
  simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
    (sum_le_sum (s := univ) (fun i _ => each i))

/-- Both masks are on at a tie. A zero output does not clear the key. -/
def compete (x y : Data d w c) : Block (Data d w c) :=
  let a := leGate y.1 x.1
  let b := leGate x.1 y.1
  let p := fun i => ripple (mask a.bits (x.2 i)).bits (mask b.bits (y.2 i)).bits
  ⟨(if a.bits then x.1 else y.1, fun i => (p i).bits),
    a.gates + b.gates + (3*(w+1)+1) + ∑ i, (2*(c+1) + (p i).gates)⟩

def bestFee (d w c : ℕ) := 2*(8*(w+1)+4) + (3*(w+1)+1) + (d+1)*(9*(c+1))

theorem compete_gates (x y : Data d w c) :
    (compete x y).gates = bestFee d w c := by
  simp only [compete, leGate, ripple, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    bestFee]
  ring

theorem compete_load (d c : ℕ) (x y : Value Poly)
    (hx : x.1.natAbs < 2^w) (hy : y.1.natAbs < 2^w) :
    (compete (load d w c x) (load d w c y)).bits = load d w c (best x y) := by
  simp only [compete, leGate_bits, load, signed_read hx, signed_read hy, ripple_bits, mask,
    decide_eq_true_eq, best, atWeight]
  rcases lt_trichotomy x.1 y.1 with lt|eq|gt
  · simp [lt.le, not_le.mpr lt, lt.ne]
  · simp [eq]
  · simp [gt.le, not_le.mpr gt, gt.ne]

/-- No coefficient is lost on the bounded domain. -/
theorem read_load {x : Entry b} (h : Valid d w x) :
    let a := load d w (coeffBits b d) x.2
    a.1.toInt = x.2.1 ∧ ∀ i, (if hi : i < d+1 then (a.2 ⟨i,hi⟩).toInt else 0) =
      x.2.2.coeff i := by
  refine ⟨signed_read h.2.1, fun i => ?_⟩
  split
  · exact signed_read (h.2.2.2 i)
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.2.2.1 (by omega))).symm

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.multiply_load
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.multiply_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.compete_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.compete_load
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.read_load
