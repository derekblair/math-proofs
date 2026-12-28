import MathProofs.DyadicRank.MomentLevelAddressCompare
import MathProofs.DyadicRank.MomentLevelSheet

/-! Filter both orientations in one pass over the raw rows for each
level. An atlas covers the remaining splits in a subtree. -/
noncomputable section
namespace DyadicRank.MomentLevel
open Finset Route
variable {n d : ℕ} {vs : List (Fin n)} {N : Input n}

def layer (N : Input n) (a : Fin n → Addr) : Input n :=
  fun x => (N x).filter fun y => across (a x) (a y)

theorem layer_entries (N : Input n) (a : Fin n → Addr) :
    Arena.entries (layer N a) ≤ Arena.entries N :=
  sum_le_sum fun _ _ => List.length_filter_le _ _

def sheet (o : Order (Fin n)) (N : Input n) (j : ℕ) :=
  (pack (layer N (address j o.vertices))).1

theorem read_sheet (o : Order (Fin n)) (N : Input n) (j : ℕ) (x : Fin n) :
    ((sheet o N j).read x).toFinset = (N x).toFinset ∩ opposite j o.vertices x := by
  rw [sheet,read_pack]
  ext y
  simp only [layer,List.mem_toFinset,List.mem_filter,mem_inter,
    across_iff j o.nodup (o.mem x) (o.mem y)]

theorem hit_sheet (o : Order (Fin n)) (N : Input n) (j : ℕ) (x y : Fin n) :
    (sheet o N j).hit x y = true ↔ y ∈ N x ∧ y ∈ opposite j o.vertices x := by
  rw [sheet,hit_pack,layer,List.mem_filter,across_iff j o.nodup (o.mem x) (o.mem y)]

def Covers (N : Input n) (P : ℕ → Sheet n) (d : ℕ) (vs : List (Fin n)) :=
  ∀ j < d, ∀ x ∈ vs.toFinset,
    ((P j).read x).toFinset = (N x).toFinset ∩ opposite j vs x

theorem covers (o : Order (Fin n)) (N : Input n) :
    Covers N (sheet o N) (depth o) o.vertices :=
  fun j _ x _ => read_sheet o N j x

variable {P : ℕ → Sheet n}

theorem Covers.children (h : Covers N P (d+1) vs) (hn : vs.Nodup) :
    Covers N (fun j => P (j+1)) d (left vs) ∧
    Covers N (fun j => P (j+1)) d (right vs) := by
  have hl : (left vs).toFinset ⊆ vs.toFinset := (halves_union vs) ▸
    (show (left vs).toFinset ⊆ (left vs).toFinset ∪ (right vs).toFinset from subset_union_left)
  have hr : (right vs).toFinset ⊆ vs.toFinset := (halves_union vs) ▸
    (show (right vs).toFinset ⊆ (left vs).toFinset ∪ (right vs).toFinset from subset_union_right)
  constructor
  · intro j hj x hx
    rw [h _ (Nat.succ_lt_succ hj) x (hl hx),opposite,if_pos hx]
  · intro j hj x hx
    rw [h _ (Nat.succ_lt_succ hj) x (hr hx),opposite,
      if_neg (disjoint_left.mp (shores hn).2.2.symm hx)]

def Same (N B : Input n) (s t : Finset (Fin n)) :=
  ∀ x ∈ s, (B x).toFinset ∩ t = (N x).toFinset ∩ t

theorem Covers.current (h : Covers N P (d+1) vs) (hn : vs.Nodup) :
    Same N (P 0).read (left vs).toFinset (right vs).toFinset ∧
    Same N (P 0).read (right vs).toFinset (left vs).toFinset := by
  have he := h 0 (Nat.succ_pos d)
  rw [← halves_union vs] at he
  constructor
  · intro x hx
    rw [he x (mem_union_left _ hx),opposite,if_pos hx,inter_assoc,inter_self]
  · intro x hx
    rw [he x (mem_union_right _ hx),opposite,
      if_neg (disjoint_left.mp (shores hn).2.2.symm hx),inter_assoc,inter_self]

end DyadicRank.MomentLevel
