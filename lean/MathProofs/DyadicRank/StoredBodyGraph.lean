import MathProofs.DyadicRank.StoredBodyOrder
import MathProofs.DyadicRank.StoredLiftSigned

/-! Discharge both premises of the reusable controller on a generated
body. The scalar is obtained at the same time as any one of the marks. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredBit StoredLift
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {p n q w : ℕ} (N : Pattern.Host n) (a : Fin n) (z : Pattern.Weight p n)

theorem masses (hp : 0 < p) (j : Pattern.Role p × Fin n) {u : List ℕ}
    (hu : u ∈ partitions p) :
    let c := program q p N a
    let v := weights q z
    primal c v u = ((Raw.mass (Pattern.grouped (Pattern.loose p N) u) z : ℤ) : ZMod q) ∧
    deriv c v (direction v j) u =
      ((Raw.mass (Pattern.grouped (Pattern.atSite N j) u) z : ℤ) : ZMod q) := by
  have hl := ((mem_partitions _ _).mp hu).1
  have he := (program_read p N a u (weights q z) (direction (weights q z) j)).trans
    (formula_eval q z j a hu N)
  have hx := scalar_mass hp N u hl z j
  have hd := marked_mass hp N u hl z j
  rw [← hx,← hd]
  exact Prod.mk.inj he

theorem grouped_program (hp : 0 < p) : StoredLift.grouped (program q p N a) N z := by
  intro j u hu
  cases j with
  | none => exact (masses N a z hp (none,a) hu).1
  | some j => exact (masses N a z hp j hu).2

theorem residue [NeZero q] (hp : 0 < p) (hN : ∀ x, x ∉ N x) (b : Bank)
    (hq : q < 2^w) (hc : cells p N < 2^w) (hb : cells p N*w ≤ b.size)
    (j : Request p n) :
    observe (weights q z) (execute (program q p N a) (weights q z) b w) j =
      (target N z j : ZMod q) := by
  have he := program_cursor q p N a
  exact StoredLift.graph (program q p N a) N hN z (supplied_program q p N a)
    (grouped_program (q := q) N a z hp) b hq (he.trans_lt hc)
    ((Nat.mul_le_mul_right w he.le).trans hb) j

end DyadicRank.StoredBody
