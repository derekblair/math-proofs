import MathProofs.DyadicRank.StoredRetainedCursor

/-! The physical pass is total even on an arbitrary bank. These
bounds charge the actual header reads separately from the payload. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)

theorem jobs (d i a : ℕ) (ha : ¬ a < 2) :
    cuts (d+1) i a =
      task i (a/2) (i+a/2) (a-a/2) :: task (i+a/2) (a-a/2) i (a/2) ::
        (cuts d i (a/2) ++ cuts d (i+a/2) (a-a/2)) := by
  rw [cuts,ite_eq_right ha]
  simp only [task,show i+a/2+(a-a/2) = i+a by omega]

theorem load_next (w : ℕ) (b : Bank) (d i a s : ℕ) :
    (load w b d i a s).next = (scan w b (cuts d i a) s).1 := by
  induction d generalizing i a s with
  | zero => rfl
  | succ d ih =>
    rw [load]
    split
    · rename_i ha
      rw [cuts,ite_eq_left ha]; rfl
    · rename_i ha
      rw [jobs d i a ha,scan,scan]
      dsimp only
      rw [scan_append,ih,ih]
      rfl

theorem load_probes (w : ℕ) (b : Bank) (d i a s : ℕ) :
    let z := load w b d i a s
    z.probes ≤ 2*w*(cuts d i a).length+z.tree.words*rate w := by
  induction d generalizing i a s with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    by_cases ha : a < 2
    · simp only [load,ha,ite_true,Nat.zero_le]
    let k := a/2
    let x := unpack s w k (i+k) (a-k) b
    let y := unpack x.next w (a-k) i k b
    let l := load w b d i k y.next
    have hu := Nat.add_le_add (unpack_cost s w k (i+k) (a-k) b).2
      (unpack_cost x.next w (a-k) i k b).2
    have hv := Nat.add_le_add (ih i k y.next) (ih (i+k) (a-k) l.next)
    rw [load,ite_eq_right ha,jobs d i a ha]
    refine (Nat.add_le_add hu hv).trans_eq ?_
    simp only [Tree.words,List.length_cons,List.length_append]
    unfold l y x k
    ring

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
