import MathProofs.PolyspacePoset.Polynomial

/-! The count and minimum in the indexed slot model, including input
and output charges. There is no hypothesis about an order's width,
a supplied matching, the support of the histogram or a cost bound. -/

namespace PolyspacePoset.Machine

def factor (n : ℕ) := (ioBits n + runRate n * slotBits n) * (5 * (n+1)^6)
def space (n : ℕ) := ioBits n + runSpace n * slotBits n

theorem factor_poly : Poly factor :=
  (io_poly.add (run_rate_poly.mul slot_poly)).mul
    ((Poly.const 5).mul ((Poly.var.add (.const 1)).pow 6))

theorem space_poly : Poly space := io_poly.add (run_space_poly.mul slot_poly)

theorem indexed_limits {n : ℕ} (p : Matrix n) :
    ((evaluate p).cost.time : ℚ) ≤ factor n * (24889/10000 : ℚ)^n ∧
    (evaluate p).cost.live ≤ space n := by
  have e := numbered_card p
  have h := run_limits (numbered p)
  have b := totalWork_bound (numbered p)
  dsimp only at h b
  rw [e] at h b
  have pos := work_pos (numbered p)
  let w := totalWork (numbered p)
  have ht : (evaluate p).cost.time ≤ (ioBits n + runRate n * slotBits n)*w := by
    change ioBits n + _ * slotBits n ≤ _
    rw [Nat.add_mul, Nat.mul_right_comm (runRate n)]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ pos) (Nat.mul_le_mul_right _ h.1)
  refine ⟨?_,Nat.add_le_add_left (Nat.mul_le_mul_right _ h.2) _⟩
  calc
    _ ≤ ((ioBits n + runRate n * slotBits n : ℕ) : ℚ) * w := by exact_mod_cast ht
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left b (by positivity :
        (0:ℚ) ≤ (↑(ioBits n + runRate n * slotBits n : ℕ) : ℚ))).trans
      unfold factor
      push_cast
      exact (mul_assoc ..).symm.le

/-- Uniform correctness, attainment, optimality and both resource
bounds on every strict order matrix, including dimension zero. -/
theorem headline :
    Poly factor ∧ Poly space ∧ ∀ {n : ℕ} (p : Matrix n),
    let r := evaluate p
    let E := extensions (numbered p).toFinset
    r.out.1 = E.card ∧
    (∃ w ∈ E, jumps w = r.out.2) ∧ (∀ w ∈ E, r.out.2 ≤ jumps w) ∧
    (r.cost.time : ℚ) ≤ factor n * (24889/10000 : ℚ)^n ∧ r.cost.live ≤ space n := by
  refine ⟨factor_poly,space_poly,?_⟩
  intro n p
  have h := minimum_correct (numbered p)
  have e : (evaluate p).out = (_,_) := run_correct (numbered p)
  dsimp only
  rw [e]
  exact ⟨rfl,h.1,h.2,indexed_limits p⟩

end PolyspacePoset.Machine
