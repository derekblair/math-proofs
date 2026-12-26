import MathProofs.DyadicRank.ProjectionFrames
import MathProofs.DyadicRank.StackChecks

/-! Width and cost of the cursor on the projection scratch area.
The width uses only the host size. A particular block reserves space
according to its actual dimensions, including zero winners. -/
namespace DyadicRank.Shared
open BufferStack Cache.Slots.Deferred.Direct

def capacity (x s : ℕ) := 1 + 522*x*s
def pointer (n : ℕ) := Nat.clog 2 (capacity n n + 1)
def cursorColumns (n x s : ℕ) := steps (projectionPlan x s) * pointer n

theorem capacity_mono {x s n r : ℕ} (hx : x ≤ n) (hs : s ≤ r) :
    capacity x s ≤ capacity n r :=
  Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) hs) _

theorem pointer_run {x s n : ℕ} (hs : s ≤ x) (hx : x ≤ n) :
    run (pointer n) (capacity x s) (code (projectionPlan x s)) 0 0 =
      some (0,cursorColumns n x s) := by
  have hc : capacity n n < 2^pointer n := Nat.le_pow_clog (by decide) (capacity n n + 1)
  exact run_eq ((capacity_mono hx (hs.trans hx)).trans_lt hc) _ _
    (by rw [zero_add]; exact projection_peak hs)

/-- Extra columns for moving the pointer can be absorbed by increasing
the transfer width in the old estimate and paying for one outer pair. -/
theorem with_moves (w B α x s : ℕ) :
    projectCost B (B+α+1) x s + steps (projectionPlan x s)*w ≤
      2*w + calculation B (α+w) x s := by
  have h₁ : projectCost B (B+α+1) x s ≤ calculation B α x s :=
    (Nat.le_add_right _ _).trans_eq (project_balance B α x s)
  have h₂ := Nat.mul_le_mul_right w (projection_steps B x s)
  refine (Nat.add_le_add h₁ h₂).trans_eq ?_
  unfold calculation
  ring

theorem with_cursor (n B α x s : ℕ) :
    projectCost B (B+α+1) x s + cursorColumns n x s ≤
      2*pointer n + calculation B (α+pointer n) x s :=
  with_moves (pointer n) B α x s

theorem cursor_rows (n B α x s r : ℕ) (hb : 1 ≤ B) (hx : s ≤ x) (hr : s ≤ r) :
    projectCost B (B+α+1) x s + cursorColumns n x s ≤
      2*pointer n + fixedWork B (α+pointer n) +
        x*(rowWork B r * MomentGrid.factor B (α+pointer n)) := by
  rw [add_assoc (2*pointer n)]
  exact (with_cursor n B α x s).trans
    (Nat.add_le_add_left (calculation_rows B _ x s r hb hx hr) _)

/-- A push needs a second adder for the capacity comparison. Reserve
the push price for each move, including each cheaper pop. -/
def checkedRate (n : ℕ) := 2*pointer n + 3
def checkedCharge (n x s : ℕ) := steps (projectionPlan x s) * checkedRate n

theorem checked_rows (n B α x s r : ℕ) (hb : 1 ≤ B) (hx : s ≤ x) (hr : s ≤ r) :
    projectCost B (B+α+1) x s + checkedCharge n x s ≤
      2*checkedRate n + fixedWork B (α+checkedRate n) +
        x*(rowWork B r * MomentGrid.factor B (α+checkedRate n)) := by
  rw [add_assoc (2*checkedRate n)]
  exact (with_moves (checkedRate n) B α x s).trans
    (Nat.add_le_add_left (calculation_rows B _ x s r hb hx hr) _)

end DyadicRank.Shared
