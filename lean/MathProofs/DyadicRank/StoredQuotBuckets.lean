import MathProofs.DyadicRank.StoredQuotCount
import MathProofs.DyadicRank.WalkBuckets

/-! Build only touched buckets. Allow a return to the starting
representative. A separate scan finds the actual returning walks. -/
namespace DyadicRank.StoredQuot
open Finset
open Route (Input Panel row member)
open Sieve.Pinned (allowed mem_allowed)
open Sieve.Pinned.Discovery
variable {n : ℕ}

def bucket (b c : Panel n) (x : Fin n) := group x (Sieve.Pinned.Discovery.expand (keys c) (keys b x))

theorem bucket_spec' (N : Input n) (f : Fin n → Fin n) (x y : Fin n) :
    let u := bucket (prepare N).1 (restrict N f).1 x
    (images u y).Nodup ∧
      ∀ a, a ∈ images u y ↔ a ∈ allowed N x y ∧ y ∈ (reps f).toFinset := by
  refine ⟨group_nodup x _ (expand_nodup _ _ (keys_spec N x).1
    (fun a => (restrict_spec N f a).1)) y,?_⟩
  intro a
  have he : y ∈ keys (restrict N f).1 a ↔ y ∈ N a ∧ y ∈ (reps f).toFinset := by
    rw [← List.mem_toFinset,(restrict_spec N f a).2,mem_inter,List.mem_toFinset]
  rw [bucket,mem_group,mem_expand,mem_keys,he,mem_allowed]
  tauto

theorem touch (N : Input n) (f : Fin n → Fin n) (x : Fin n) :
    let u := bucket (prepare N).1 (restrict N f).1 x
    u.touched.Nodup ∧ u.touched.toFinset ⊆ (reps f).toFinset ∧
      ∀ y ∈ (reps f).toFinset, (images u y).toFinset = allowed N x y := by
  let u := bucket (prepare N).1 (restrict N f).1 x
  have hu : Indexed u := (group_indexed _ _).1
  refine ⟨hu.1,?_,?_⟩
  · intro y hy
    have h := (hu.2 y).mp (List.mem_toFinset.mp hy)
    cases he : images u y with
    | nil => exact (h he).elim
    | cons a l =>
      have ha : a ∈ images u y := by rw [he]; exact List.mem_cons_self
      exact (((bucket_spec' N f x y).2 a).mp ha).2
  · intro y hy
    ext a
    rw [List.mem_toFinset,(bucket_spec' N f x y).2 a,and_iff_left hy]

def back (b : Panel n) (x : Fin n) :=
  (keys b x).filter fun a => decide (a ≠ x) && member (row b a) x

theorem back_spec (N : Input n) (x : Fin n) :
    (back (prepare N).1 x).Nodup ∧ (back (prepare N).1 x).toFinset = allowed N x x := by
  refine ⟨(keys_spec N x).1.filter _,?_⟩
  ext a
  have h : member (row (prepare N).1 a) x = true ↔ x ∈ N a :=
    MomentTwin.probe_iff N a x
  rw [List.mem_toFinset,back,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,mem_keys,h,mem_allowed]
  tauto

end DyadicRank.StoredQuot
