import MathProofs.DyadicRank.MomentKeyBook

/-! Route all retained arcs once. Keep the empty flag from each
filtered list before inserting its representative into the table. -/
noncomputable section
namespace DyadicRank.MomentKey
open Finset MomentLevel
open Route (Input)
variable {n d : ℕ} {vs : List (Fin n)} {P : ℕ → Book n} {N : Input n}

def books (o : Order (Fin n)) (N : Input n) (j : ℕ) : Book n :=
  if j < depth o then
    indexRows (layer N (addresses j o.vertices).1)
  else ⟨fun _ => none,fun _ _ => false⟩

def Ready (N : Input n) (P : ℕ → Book n) (d : ℕ) (vs : List (Fin n)) :=
  ∀ j < d, (P j).Unique ∧ ∀ x ∈ vs.toFinset,
    (P j).read ((P j).key x) = (N x).toFinset ∩ opposite j vs x

theorem ready (o : Order (Fin n)) (N : Input n) :
    Ready N (books o N) (depth o) o.vertices := by
  intro j hj
  rw [books,ite_eq_left hj,(addresses_spec j o).1]
  refine ⟨index_unique _,fun x _ => ?_⟩
  rw [index_read]
  ext y
  simp only [layer,List.mem_toFinset,List.mem_filter,mem_inter,
    across_iff j o.nodup (o.mem x) (o.mem y)]

theorem Ready.children (h : Ready N P (d+1) vs) (hn : vs.Nodup) :
    Ready N (fun j => P (j+1)) d (left vs) ∧ Ready N (fun j => P (j+1)) d (right vs) := by
  constructor
  · intro j hj
    obtain ⟨hu,he⟩ := h _ (Nat.succ_lt_succ hj)
    rw [← halves_union vs] at he
    refine ⟨hu,fun x hx => ?_⟩
    rw [he x (mem_union_left _ hx),opposite,ite_eq_left hx]
  · intro j hj
    obtain ⟨hu,he⟩ := h _ (Nat.succ_lt_succ hj)
    rw [← halves_union vs] at he
    refine ⟨hu,fun x hx => ?_⟩
    rw [he x (mem_union_right _ hx),opposite,
      ite_eq_right (disjoint_left.mp (shores hn).2.2.symm hx)]

def Local (N : Input n) (D : Book n) (s t : Finset (Fin n)) :=
  ∀ x ∈ s, D.read (D.key x) = (N x).toFinset ∩ t

theorem Ready.split (h : Ready N P (d+1) vs) (hn : vs.Nodup) :
    Local N (P 0) (left vs).toFinset (right vs).toFinset ∧
    Local N (P 0) (right vs).toFinset (left vs).toFinset := by
  have he := (h 0 (Nat.succ_pos d)).2
  rw [← halves_union vs] at he
  constructor
  · intro x hx
    rw [he x (mem_union_left _ hx),opposite,ite_eq_left hx]
  · intro x hx
    rw [he x (mem_union_right _ hx),opposite,
      ite_eq_right (disjoint_left.mp (shores hn).2.2.symm hx)]

end DyadicRank.MomentKey
