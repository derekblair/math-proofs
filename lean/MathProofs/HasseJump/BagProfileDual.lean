import MathProofs.HasseJump.BagProfileBlockTable
import MathProofs.HasseJump.BagLeafSegment

/-! # Complementary targets on a constant-mask path

Fix the free capacity after subtracting the mask. A feasible sum
exists exactly when the first path fits on its own and the second
compares below the unused capacities. This gives a single target
for the other leaf and a direct way to read a joint block.
-/

namespace HasseJump.Frontier.Profile

variable {a b s : List ℕ} {k : ℕ}

def spare (k : ℕ) (a : List ℕ) := a.map (k - ·)

theorem Below.spare_rev (h : Below a b) (k : ℕ) : Below (spare k b) (spare k a) := by
  induction h with
  | nil => exact .nil
  | step le _ ih => exact .step (Nat.sub_le_sub_left le k) ih
  | left le _ ih => exact .right (Nat.sub_le_sub_left le k) ih
  | right le _ ih => exact .left (Nat.sub_le_sub_left le k) ih

theorem SumPath.spare_bound (path : SumPath a b s) (ok : ∀ x ∈ s, x ≤ k) :
    (∀ x ∈ a, x ≤ k) ∧ Below b (spare k a) := by
  induction path with
  | nil => exact ⟨by simp,.nil⟩
  | step _ ih =>
    obtain ⟨le,tail⟩ := List.forall_mem_cons.mp ok
    obtain ⟨small,h⟩ := ih tail
    exact ⟨List.forall_mem_cons.mpr ⟨by omega,small⟩,.step (by dsimp only; omega) h⟩
  | left _ ih =>
    obtain ⟨le,tail⟩ := List.forall_mem_cons.mp ok
    obtain ⟨small,h⟩ := ih tail
    exact ⟨List.forall_mem_cons.mpr ⟨by omega,small⟩,.right (by dsimp only; omega) h⟩
  | right _ ih =>
    obtain ⟨le,tail⟩ := List.forall_mem_cons.mp ok
    obtain ⟨small,h⟩ := ih tail
    exact ⟨small,.left (by dsimp only; omega) h⟩

theorem spare_sum (ok : ∀ x ∈ a, x ≤ k) : (a.map fun _ => k) ∈ sums k a (spare k a) := by
  rw [mem_sums]
  refine ⟨?_,by simp⟩
  induction a with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨le,tail⟩ := List.forall_mem_cons.mp ok
    have path := SumPath.step (x := x) (y := k-x) (ih tail)
    rw [Nat.add_sub_of_le le] at path
    exact path

theorem spare_iff : (∃ s, s ∈ sums k a b) ↔ (∀ x ∈ a, x ≤ k) ∧ Below b (spare k a) := by
  constructor
  · rintro ⟨s,m⟩
    obtain ⟨path,ok⟩ := mem_sums.mp m
    exact path.spare_bound ok
  rintro ⟨ok,h⟩
  obtain ⟨t,m,_⟩ := sums_replace (Below.refl a) h (spare_sum ok)
  exact ⟨t,m⟩

/-- A single block solver call at the capacity word. The original
alignments and a sum-path enumeration are unnecessary as input. -/
theorem Block.read_spare {V : Type} [DecidableEq V] {M : Finset V}
    {u v : List (Finset V)} (both : Block.Shared M u v)
    (cx : Block.Connected u) (cy : Block.Connected v)
    (hx : Below (u.map (Block.load M)) a) (hy : Below (v.map (Block.load M)) (spare k a))
    (ok : ∀ x ∈ a, x ≤ k) :
    let target := reduce (a.map fun _ => k)
    ∃ ps, Block.solve (Block.load M) (Block.load M) u v target = some ps ∧
      Block.Witness M k (Block.bags ps) target ∧ Block.Contains u (Block.bags ps) ∧
      Block.Contains v (Block.bags ps) ∧ (Block.bags ps).length ≤ u.length + v.length :=
  Block.reconstruct both cx cy hx hy (spare_sum ok)

end HasseJump.Frontier.Profile

namespace HasseJump.Frontier.Detour.Leaf
open Profile Finset

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A C : Area n} {s t : Target n}
    {a b : List ℕ}

/-- A feasible pair of words sends every matching partial second-side
row to the complementary target of the first word. -/
theorem spare_rows (sym : ∀ x y, G x y = G y x)
    (pair : ∃ w, w ∈ sums (k+1-C.card) a b) (ne : b ≠ []) :
    targetRows G U A k (segment C s t b) ⊆
      targetRows G U A k (segment C s t (spare (k+1-C.card) a)) :=
  (segment_le (.refl _) (.refl _) (spare_iff.mp pair).2 ne).rows sym

theorem spare_reduce_rows (sym : ∀ x y, G x y = G y x) (ne : a ≠ []) (budget : ℕ) :
    targetRows G U A k (segment C s t (spare budget (reduce a))) =
      targetRows G U A k (segment C s t (spare budget a)) := by
  obtain ⟨⟨l,r⟩,_⟩ := reduce_spec a
  have left := l.spare_rev budget
  have right := r.spare_rev budget
  have full : spare budget a ≠ [] := by simpa [spare] using ne
  exact Subset.antisymm
    ((segment_le (.refl _) (.refl _) left (mt (below_empty left).mp full)).rows sym)
    ((segment_le (.refl _) (.refl _) right full).rows sym)

end HasseJump.Frontier.Detour.Leaf
