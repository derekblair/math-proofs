import MathProofs.PolyspacePoset.HistogramCode

/-! One program per dimension, with its data supplied by the matrix
prefix. The time observation counts executed assignments and branches.
The space observation covers all accessed data, including the input.
Neither includes the expanded control tree itself. -/
namespace PolyspacePoset.Store
open Machine Serial Finset

def outBase (n : ℕ) := n*n + (n+1)*digits n
def dataSpace (n : ℕ) := outBase n + histogramFee n + readFee n
def bitFactor (n : ℕ) := (histogramFee n + readFee n)*(5*(n+1)^6)

theorem data_poly : Poly dataSpace :=
  (((Poly.var.mul .var).add ((Poly.var.add (.const 1)).mul digits_poly)).add
    histogram_poly).add read_poly

theorem factor_bound : Poly bitFactor :=
  (histogram_poly.add read_poly).mul ((Poly.const 5).mul ((Poly.var.add (.const 1)).pow 6))

variable {n : ℕ} {p : Machine.Matrix n} {m : Memory}

def program (p : Machine.Matrix n) :=
  Code.seq (histogramCode p (n*n)) (readCode n (n*n) (outBase n))

variable [PartialOrder (Point p)] [DecidableLT (Point p)]

theorem clock_bound {k : ℕ} (h : k ≤ histogramFee n * totalWork (numbered p) + readFee n) :
    (k : ℚ) ≤ bitFactor n * (24889/10000 : ℚ)^n := by
  have b := totalWork_bound (numbered p)
  dsimp only at b
  rw [numbered_card] at b
  have t : k ≤ (histogramFee n + readFee n)*totalWork (numbered p) := by
    rw [Nat.add_mul]
    exact h.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (work_pos (numbered p))) _)
  calc
    _ ≤ ((histogramFee n + readFee n : ℕ) : ℚ) * totalWork (numbered p) := by exact_mod_cast t
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left b (by positivity :
        (0:ℚ) ≤ (↑(histogramFee n + readFee n : ℕ) : ℚ))).trans
      unfold bitFactor
      push_cast
      exact (mul_assoc ..).symm.le

def Correct (p : Machine.Matrix n) [PartialOrder (Point p)] [DecidableLT (Point p)]
    (m : Memory) (c : Code) :=
  let r := run c m
  let E := extensions (numbered p).toFinset
  let b := outBase n
  let j := readBinary (sample r.mem (b+digits n) (n+1))
  readBinary (sample r.mem b (digits n)) = E.card ∧
    (∃ x ∈ E, jumps x = j) ∧ (∀ x ∈ E, j ≤ jumps x) ∧
    (r.ticks : ℚ) ≤ bitFactor n * (24889/10000 : ℚ)^n ∧ r.top ≤ dataSpace n ∧
    bounded (dataSpace n) c (fun i => m i.val) = some (fun i => r.mem i.val,r.ticks)

theorem program_ok (pm : Reads false m p) : Correct p m (program p) := by
  obtain ⟨binsAt,ticks,extent⟩ := histogram_ok pm le_rfl
  have g := read_ok (b := outBase n) binsAt le_rfl
  obtain ⟨x,y⟩ := split_holds g.out
  rw [binary_size] at y
  have s := sample_holds x
  have u := sample_holds y
  rw [binary_size] at s
  rw [resultBits,binary_size] at u
  have fit : (readout (bins p)).out.1 < 2^digits n := ZMod.val_lt _
  have mins := minimum_correct (numbered p)
  have time := clock_bound (Nat.add_le_add ticks g.steps)
  have top : (run (program p) m).top ≤ dataSpace n :=
    max_le (extent.trans (by unfold dataSpace outBase; omega))
      (g.extent.trans (by unfold dataSpace; omega))
  have h₁ := congrArg readBinary s
  have h₂ := congrArg readBinary u
  rw [read_binary fit,result_eq] at h₁
  rw [read_binary (show (readout (bins p)).out.2 < 2^(n+1) from first_bound _),result_eq] at h₂
  refine ⟨h₁,?_,?_,time,top,bounded_ok _ _ top⟩
  · exact h₂.symm ▸ mins.1
  · exact h₂.symm ▸ mins.2

end PolyspacePoset.Store
