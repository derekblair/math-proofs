import MathProofs.DyadicRank.BoardSpace
import MathProofs.DyadicRank.FactorTree

/-! Sum the selected identifiers, determinant words and projection
entries over the whole order. The two directed boards at each split
share the original right factors in the host array. -/
noncomputable section
namespace DyadicRank.Cache
open Route Arena Sparse
variable {n : ℕ} {N : Input n} {h : Heap n} {p d : ℕ} {vs : List (Fin n)}

def storage : (d : ℕ) → (vs : List (Fin n)) → Forest d vs → ℕ
  | 0, _, _ => 0
  | d+1, vs, f =>
    storage d (left vs) f.1 + storage d (right vs) f.2.1 +
      boardBits f.2.2.1 + boardBits f.2.2.2

def capacity (n r d m : ℕ) := d*m*perVertex n r + directoryFee d*(spanBits n r+1)

theorem storage_le (t : Represents h d p (route N d vs).1) (r : ℕ)
    (hr : bounded (host N) r d vs) :
    storage d vs (prepare (shared n) h d vs p).saved ≤ capacity n r d vs.length := by
  induction d generalizing vs p with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    simp only [Represents,route] at t
    obtain ⟨hx,hy,hl,hu⟩ := split_bounds hr
    have ht := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (ih t.2.1 hl) (ih t.2.2.1 hu)) (boardBits_le t.2.2.2.1 r hx))
      (boardBits_le t.2.2.2.2 r hy)
    refine ht.trans_eq ?_
    rw [show vs.length = (left vs).length + (right vs).length by
      rw [← List.length_append,join]]
    unfold capacity
    rw [directoryFee]
    ring

theorem retained (o : Order (Fin n)) (N : Input n) (r : ℕ)
    (hr : bounded (host N) r (depth o) o.vertices) :
    let a := Arena.compile o N
    let v := restore n a
    let z := prepare (shared n) v.mem (depth o) o.vertices v.root
    sizeBits a + storage (depth o) o.vertices z.saved ≤
      (2*setup n (Arena.entries N)+3)*word n (Arena.entries N) + capacity n r (height n) n := by
  have ht := storage_le (compiled o N).1.tree r hr
  refine Nat.add_le_add (compiled o N).2 (ht.trans_eq ?_)
  rw [depth_eq,length_eq]

end DyadicRank.Cache
