import MathProofs.DyadicRank.MomentSepScale

/-! All universal outgoing rows are identified from the lists.
The witness colour and the component labels certify the outcome,
but are absent from the automatic execution. -/
noncomputable section
namespace DyadicRank.MomentSep
open MomentJoint (Above)
open MomentTwin (Undirected)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n r M : ℕ} {N : Input n} {f : Flag n} {o : Order (Fin n)} {w : Rows n 3}

structure Stair (o : Order (Fin n)) (N : Input n) (f : Flag n) (r : ℕ) : Prop where
  closed : Closed N (hubs N) f
  parts : Groups N (hubs N) f false r 3
  above : Above (erase N (hubs N)) 2 f
  residual : bounded (Sparse.host (MomentIsland.part (erase N (hubs N)) f true))
    1 (depth o) o.vertices
  nonempty : 1 ≤ n
  large : 2^27 ≤ r
  entries : n*(7*r^3) ≤ Arena.entries N

theorem staircase (hu : Undirected N) (hn : ∀ x, x ∉ N x) (h : Stair o N f r)
    (M : ℕ) (w : Rows n 3) :
    colour N (hubs N) = f ∧
      (seven o N (hubs N) f M w).units ≤ 8*Arena.entries N := by
  have hh := fun x hx => (mem_hubs hn x).mp hx
  exact ⟨discover hu hn h.closed h.parts h.above,
    (global_bound hu hn hh h.closed (group_rows h.parts) h.residual M w).trans
      (scale o N h.nonempty h.large h.entries)⟩

theorem automatic_stair (hu : Undirected N) (hn : ∀ x, x ∉ N x) (h : Stair o N f r)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (s : Cells) :
    Priced o N (hubs N) M w s (8*Arena.entries N) := by
  obtain ⟨he,hz⟩ := staircase hu hn h M w
  have hr := h.large
  have hv := h.nonempty
  have hh := (Nat.le_mul_of_pos_right n
    (Nat.mul_pos (by decide : 0 < 7) (pow_pos (by omega : 0 < r) 3))).trans h.entries
  exact priced hn hm hw le_rfl (offered he (by unfold MomentTrial.base; omega) hz) s

end DyadicRank.MomentSep
