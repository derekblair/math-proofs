import MathProofs.DyadicRank.StoredWalkLeaves
import MathProofs.DyadicRank.StoredWalkSource

/-! A product uses the product tag. An addition uses the affine tag
with coefficient one. Both preserve the operand addresses. -/
noncomputable section
namespace DyadicRank.StoredWalk
open StoredBit
variable {p n : ℕ} (q : ℕ) (w : Site p n → ℤ)

def opOf (g : Gate) : Heap.Op (ZMod q) :=
  ⟨0, g.x, g.y, if g.mul then none else some 1⟩

def translate : Code → Stream.Code (ZMod q)
  | [] => seedFile q w
  | g :: t => .gate (opOf q g) :: translate t

theorem cursor_eq (t : Code) :
    Stream.cursor (translate q w t) = cursor (base p n) t := by
  induction t with
  | nil => simp [translate, seedFile, initial_cursor, slots_eq, cursor]
  | cons g t ih =>
    simp only [translate, Stream.cursor, Stream.dst, ih, opOf, cursor, List.length_cons]
    omega

theorem leaves_eq (t : Code) :
    Stream.leaves (translate q w t) = Stream.leaves (seedFile q w) := by
  induction t with
  | nil => rfl
  | cons g t ih => exact ih

theorem live_eq (t : Code) {j : ℕ} (hj : live (base p n) t j) :
    j ∈ Stream.live (translate q w t) := by
  induction t with
  | nil =>
    apply Stream.leaves_live
    exact (initial_spec _ _ (j := j) (by rw [slots_eq]; exact hj)).1
  | cons g t ih =>
    rw [live] at hj
    simp only [translate, Stream.live, Finset.mem_insert, Stream.dst, opOf, cursor_eq, Nat.add_zero]
    exact hj.imp_right ih

theorem translate_legal {t : Code} (h : legal (base p n) t) :
    Stream.legal (translate q w t) := by
  induction t with
  | nil => exact initial_legal _ _
  | cons g t ih =>
    exact ⟨ih h.1, live_eq q w t h.2.1, live_eq q w t h.2.2⟩

end DyadicRank.StoredWalk
