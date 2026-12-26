import SharpKLInwardFiniteCoverBase

namespace SharpKL
open scoped BigOperators

def logPowerFold48 (b₂ d₂ : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | fuels+1, j, x, y =>
      2*logScale48*x/((2*j+1)*y) + logPowerFold48 b₂ d₂ fuels (j+1) (x*b₂) (y*d₂)

private theorem logPowerFold48_sum (b d : ℕ) (m j : ℕ) :
    logPowerFold48 (b^2) (d^2) m j (b^(2*j+1)) (d^(2*j+1)) =
      ∑ i ∈ Finset.range m, logNum48 b (j+i)/logDen48 d (j+i) := by
  induction m generalizing j with
  | zero => simp [logPowerFold48]
  | succ m ih =>
    rw [logPowerFold48,Finset.sum_range_succ']
    have h (x : ℕ) : x^(2*j+1)*x^2=x^(2*(j+1)+1) := by
      rw [←pow_add]
      congr 1
    rw [h b,h d,ih]
    rw [Nat.add_zero]
    have he : (∑ i ∈ Finset.range m, logNum48 b (j+1+i)/logDen48 d (j+1+i)) =
        ∑ i ∈ Finset.range m, logNum48 b (j+(i+1))/logDen48 d (j+(i+1)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show j+1+i=j+(i+1) by omega]
    rw [he]
    unfold logNum48 logDen48
    ac_rfl

def logFloorFold48 (b d : ℕ) : ℕ := logPowerFold48 (b^2) (d^2) 16 0 b d

theorem logFloorFold48_eq (b d : ℕ) : logFloorFold48 b d=logFloor48 b d := by
  have hh := logPowerFold48_sum b d 16 0
  simpa only [logFloorFold48,logFloor48,Nat.mul_zero,Nat.zero_add,pow_one] using hh

def logFoldLift48 (P Q e : ℕ) : ℕ × ℕ :=
  let L := logFloorFold48 (P-Q) (P+Q)
  let C := logFloorFold48 1 3
  (L+e*C,L+e*C+17*(e+1))

def logFoldDirected48 (P Q fuel : ℕ) : ℕ × ℕ :=
  let r := reduceDen P fuel Q
  logFoldLift48 P r.1 r.2

theorem logFoldDirected48_eq (P Q fuel : ℕ) : logFoldDirected48 P Q fuel=logDirected48 P Q fuel := by
  simp only [logFoldDirected48,logDirected48,logFoldLift48,logLift48,logFloorFold48_eq]

#print axioms logFoldDirected48_eq
end SharpKL
