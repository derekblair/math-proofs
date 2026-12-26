import HasseLagrangeSigns
import HasseOrderPositive
import HasseInputClock

/-! A single reconstruction clock for all the compatible orders of
one input. The mask depends only on the two lengths. No sample values,
recursive solves or allocated pair words are needed to compute it. -/
namespace HasseCounting.Stack
open HasseVertexCoverFPT

namespace Reader

/-- Evaluate the same integer minor tests as the grid builder. -/
def tableNodes (h n : ℕ) : List ℕ :=
  kept (fun j => decide (Minor.minorsBad (Layout.width h n)
    (Grid.pt (Grid.acceptZ h) Grid.powerZ (j+1)) (types h - 1) (2*h+2) = 0))
    (Layout.points h n)

theorem tableNodes_eq (I : Input) :
    tableNodes (Exec.core I).length I.n = retained I := by
  have mask : Grid.maskBits (Layout.width (Exec.core I).length (Fintype.card (Vertex I)))
      (Grid.acceptZ (Exec.core I).length) Grid.powerZ (types (Exec.core I).length - 1)
      (2*(Exec.core I).length+2) (Layout.points (Exec.core I).length (Fintype.card (Vertex I))) =
      bits (gridBit (Exec.core I) (Fintype.card (Vertex I)))
        (Layout.points (Exec.core I).length (Fintype.card (Vertex I))) :=
    Grid.fixed_grid (Exec.core I) (Layout.width_ok _ _)
  unfold tableNodes retained
  rw [vertex_card] at mask ⊢
  apply kept_of_bits
  exact mask

end Reader

namespace SampleSweep
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def reconstructionTicks (h n : ℕ) :=
  Lagrange.positiveTicks (Reader.tableNodes h n).length (Reader.pairWidth h n)
    (Points.interpWidth n)

/-- The production solver stores all numerators over one. A compatible
order makes the recovered coefficient strictly positive. -/
theorem reconstruction_eq (I : Input) (j : ℕ) (hv : Loop.valid I j = true) :
    (stage pairedPrograms).reconstruction I j = reconstructionTicks (Exec.core I).length I.n := by
  let e := stage pairedPrograms
  have value : Lagrange.lagrange (e.points I) (e.nums I j) 1 (e.count I) =
      (((Cons.interpNat (Points.order I j) : ℕ) : ℤ) : ℚ) := by
    rw [Int.cast_natCast]
    exact e.recovery I j
  have pos : 0 < (Cons.interpNat (Points.order I j) : ℤ) :=
    by exact_mod_cast Points.interpNat_pos I j hv
  rw [reconstructionTicks, Reader.tableNodes_eq]
  exact Lagrange.positiveTicks_exact (e.points I) (e.nums I j) (e.count I) (e.pwidth I)
    (Points.interpWidth I.n) (fun i hi j' hj h => e.hinj I i j' hi hj h)
    ((Points.interpWidth_pos I.n).trans (e.hwidth I)) (e.hwidth I) pos value

theorem reconstruction_bounds (I : Input) :
    callFloor I ≤ reconstructionTicks (Exec.core I).length I.n ∧
    reconstructionTicks (Exec.core I).length I.n ≤
      Lagrange.lagrangeCost (Reader.retained I).length (width I) (Points.interpWidth I.n) := by
  have wide := Reader.width_output (Exec.core I).length I.n
  have hp := (Points.interpWidth_pos I.n).trans wide
  rw [reconstructionTicks, Reader.tableNodes_eq, Lagrange.positiveTicks,
    ← Lagrange.lagrangeTicks_closed _ _ _ _ _ hp wide]
  exact ⟨(lag_floor I).trans (Lagrange.lagrangeTicks_lower _ _ _ _ _),
    Lagrange.lagrangeTicks_le _ _ _ _ _ hp⟩

end SampleSweep
end HasseCounting.Stack
