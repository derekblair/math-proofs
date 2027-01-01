import MathProofs.DyadicRank.StoredCoverGroup

/-! The right panel keeps just the selected representatives.
A missing bucket means that the entire intersection is empty. -/
namespace DyadicRank.StoredCover
open Finset
open Route (Input Panel)
open StoredQuot (reps restrict restrict_spec)
open Sieve.Pinned (sources)
open Sieve.Pinned.Discovery (Indexed images keys prepare keys_spec mem_keys
  expand_nodup mem_expand)
variable {n : ℕ}

def common (N : Input n) (x y : Fin n) := (N x).toFinset ∩ sources N y

theorem mem_common (N : Input n) (x y a : Fin n) :
    a ∈ common N x y ↔ a ∈ N x ∧ y ∈ N a := by
  simp [common,sources]

def bucket (b c : Panel n) (x : Fin n) := group (Sieve.Pinned.Discovery.expand (keys c) (keys b x))

theorem bucket_spec' (N : Input n) (f : Fin n → Fin n) (x y : Fin n) :
    let u := bucket (prepare N).1 (restrict N f).1 x
    (images u y).Nodup ∧
      ∀ a, a ∈ images u y ↔ a ∈ common N x y ∧ y ∈ (reps f).toFinset := by
  refine ⟨group_nodup _ (expand_nodup _ _ (keys_spec N x).1
    (fun a => (restrict_spec N f a).1)) y,?_⟩
  intro a
  have he : y ∈ keys (restrict N f).1 a ↔ y ∈ N a ∧ y ∈ (reps f).toFinset := by
    rw [← List.mem_toFinset,(restrict_spec N f a).2,mem_inter,List.mem_toFinset]
  rw [bucket,mem_group,mem_expand,mem_keys,he,mem_common,and_assoc]

theorem touch (N : Input n) (f : Fin n → Fin n) (x : Fin n) :
    let u := bucket (prepare N).1 (restrict N f).1 x
    u.touched.Nodup ∧ u.touched.toFinset ⊆ (reps f).toFinset ∧
      ∀ y ∈ (reps f).toFinset, (images u y).toFinset = common N x y := by
  let u := bucket (prepare N).1 (restrict N f).1 x
  have hu : Indexed u := (group_indexed _).1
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

end DyadicRank.StoredCover
