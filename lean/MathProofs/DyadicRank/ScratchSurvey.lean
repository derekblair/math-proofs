import MathProofs.DyadicRank.ScratchSpan
import MathProofs.DyadicRank.ForwardCounts

/-! A single peak word sizes both reusable arrays. The upper-bound
characterization includes the empty vertex type. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Scratch
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth before before_spec)
open Packed (headWidth vertex_fit)
open Route (Input)
variable {n p : ℕ}

def higher {D : ℕ} (u v : Word D) :=
  if (before u v).1 then v else u

def measure (a : Neighbor.Index n) (u : Word (headWidth n)) (x : Fin n) :=
  higher u (volume a x)

def survey (a : Neighbor.Index n) :=
  Neighbor.vertices (measure a) (narrow (headWidth n) 0)

theorem measure_spec (N : Input n) (hp : p ≠ 0) (u : Word (headWidth n)) (x : Fin n) :
    (measure (padded N p) u x).val = max u.val (demand N x) := by
  simp only [measure,higher,before_spec,decide_eq_true_eq,volume_spec N hp]
  split
  · rename_i h
    exact (volume_spec N hp x).trans (max_eq_right h.le).symm
  · rename_i h
    exact (max_eq_left (le_of_not_gt h)).symm

private theorem measure_fold (N : Input n) (hp : p ≠ 0) (xs : List (Fin n))
    (u : Word (headWidth n)) (k : ℕ) :
    (xs.foldl (measure (padded N p)) u).val ≤ k ↔
      u.val ≤ k ∧ ∀ x ∈ xs, demand N x ≤ k := by
  induction xs generalizing u with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,measure_spec N hp,max_le_iff,List.forall_mem_cons,and_assoc]

theorem survey_iff (N : Input n) (hp : p ≠ 0) (k : ℕ) :
    (survey (padded N p)).val ≤ k ↔ ∀ x, demand N x ≤ k := by
  rw [survey,Neighbor.vertices_spec,measure_fold N hp]
  simp [narrow_ok (headWidth n) 0 (by positivity)]

theorem survey_le (N : Input n) (hp : p ≠ 0) :
    (survey (padded N p)).val ≤ min (Linked.arcs N) (walks N) := by
  apply (survey_iff N hp _).mpr
  intro x
  have h := Linked.row_bound (Forward.mirror N) x
  rw [Forward.arcs_eq,Forward.walks_eq] at h
  exact h

/-- Only the endpoint cursor uses the narrower word. -/
def clip (n : ℕ) (b : Word (headWidth n)) : Word (cursorWidth n) :=
  let v := narrow (headWidth n) n
  narrow (cursorWidth n) (if (before v b).1 then v.val else b.val)

theorem clip_spec (n : ℕ) (b : Word (headWidth n)) :
    (clip n b).val = min n b.val := by
  have hf : n < 2^headWidth n :=
    (vertex_fit n).trans_le (Nat.pow_le_pow_right (by decide) (by unfold headWidth; omega))
  simp only [clip,before_spec,narrow_ok _ _ hf,decide_eq_true_eq]
  split
  · rename_i h
    rw [min_eq_left h.le,narrow_ok _ _ (vertex_fit n)]
  · rename_i h
    have hu := le_of_not_gt h
    rw [min_eq_right hu,narrow_ok _ _ (hu.trans_lt (vertex_fit n))]

end DyadicRank.Sieve.Pinned.Discovery.Scratch
