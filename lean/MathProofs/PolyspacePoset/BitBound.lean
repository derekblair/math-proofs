import MathProofs.PolyspacePoset.Readout

/-! End-to-end bounds for the serial trace, including the retained input
and the high-water mark for an arena starting at any offset. -/

namespace PolyspacePoset.Serial
open Machine

def duration (n : ℕ) := (control n + ceiling n * runRate n) * (5 * (n+1)^6)
def capacity (n : ℕ) := control n + ceiling n * runSpace n

open Poly in
theorem control_poly : Poly control := by
  have board := (width_poly.add (const 1)).mul record_poly
  have buf := ((const 8).mul board).add ((const 32).mul record_poly)
  have scan := (((var.add (const 1)).mul cursor_poly).add
    ((const 2).mul cursor_poly)).add rectangle_poly
  exact (const 64).mul (((buf.add scan).add record_poly).add (const 1))

open Poly in
theorem ceiling_poly : Poly ceiling := by
  have plus := ((const 32).mul digits_poly).add (const 1)
  have d := digits_poly.add (const 1)
  have times := (digits_poly.mul ((d.add plus).add plus)).add d
  exact ((control_poly.add plus).add times).add ((var.add (const 4)).mul control_poly)

theorem duration_poly : Poly duration :=
  (control_poly.add (ceiling_poly.mul run_rate_poly)).mul
    ((Poly.const 5).mul ((Poly.var.add (.const 1)).pow 6))

theorem capacity_poly : Poly capacity := control_poly.add (ceiling_poly.mul run_space_poly)

theorem serial_limits {n : ℕ} (p : Machine.Matrix n) :
    ((execute p).log.cost.time : ℚ) ≤ duration n * (24889/10000 : ℚ)^n ∧
    (execute p).log.cost.live ≤ capacity n := by
  have h := run_limits (numbered p)
  have b := totalWork_bound (numbered p)
  dsimp only at h b
  rw [numbered_card] at h b
  have sim := (numbered_sim p).2
  let w := totalWork (numbered p)
  have ht : (execute p).log.cost.time ≤ (control n + ceiling n * runRate n)*w := by
    change control n + _ ≤ _
    rw [Nat.add_mul,Nat.mul_assoc]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (work_pos (numbered p)))
      (sim.1.trans (Nat.mul_le_mul_left _ h.1))
  refine ⟨?_,Nat.add_le_add_left (sim.2.trans (Nat.mul_le_mul_left _ h.2)) _⟩
  calc
    _ ≤ ((control n + ceiling n * runRate n : ℕ) : ℚ) * w := by exact_mod_cast ht
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left b (by positivity :
        (0:ℚ) ≤ (↑(control n + ceiling n * runRate n : ℕ) : ℚ))).trans
      unfold duration
      push_cast
      exact (mul_assoc ..).symm.le

theorem serial_count :
    Poly duration ∧ Poly capacity ∧ ∀ {n : ℕ} (p : Machine.Matrix n),
    let r := execute p
    let E := extensions (numbered p).toFinset
    r.out.1 = E.card ∧
    (∃ w ∈ E, jumps w = r.out.2) ∧ (∀ w ∈ E, r.out.2 ≤ jumps w) ∧
    (r.log.cost.time : ℚ) ≤ duration n * (24889/10000 : ℚ)^n ∧
    r.log.cost.live ≤ capacity n ∧
    ∀ base, r.log.place (base + capacity n) base =
      some (r.log.cost.time,base + r.log.cost.live) := by
  refine ⟨duration_poly,capacity_poly,?_⟩
  intro n p
  have h := minimum_correct (numbered p)
  have e : (execute p).out = (_,_) := (numbered_sim p).1.trans (run_correct (numbered p))
  have b := serial_limits p
  dsimp only
  rw [e]
  exact ⟨rfl,h.1,h.2,b.1,b.2,fun _ => placed _ (Nat.add_le_add_left b.2 _)⟩

end PolyspacePoset.Serial
