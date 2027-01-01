import MathProofs.Erdos151.RamseyColor104

/-! Break both traversals of the disjointness matrix into short lists.
The bits of the front block occupy the low positions. -/
namespace Erdos151.ActiveCuts.RowMasks.Color104
open Color102 Color103

def blocked (a : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | b :: bs => disjointMask a b ||| (blocked a bs <<< b.length)

theorem append (a : ℕ) (xs ys : List ℕ) :
    disjointMask a (xs ++ ys) = disjointMask a xs ||| (disjointMask a ys <<< xs.length) := by
  induction xs with
  | nil => simp [disjointMask]
  | cons x xs ih =>
    rw [List.cons_append,disjointMask,ih,Nat.shiftLeft_or_distrib,disjointMask,
      List.length_cons,Nat.shiftLeft_add]
    rw [Nat.or_assoc,Nat.or_assoc,Nat.or_comm ((disjointMask a ys <<< xs.length) <<< 1)]

theorem blocked_eq (a : ℕ) (bs : List (List ℕ)) : blocked a bs = disjointMask a bs.flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [blocked,ih,List.flatten_cons,append]

def matrix (bs : List (List ℕ)) := bs.flatMap (fun b => b.map (fun a => blocked a bs))

theorem matrix_eq (bs : List (List ℕ)) :
    matrix bs = maskList bs.flatten bs.flatten := by
  have eq (xs : List ℕ) :
      maskList bs.flatten xs = xs.map (fun a => disjointMask a bs.flatten) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [maskList,ih,List.map_cons]
  rw [eq]
  simp only [matrix,blocked_eq,List.map_flatten,List.flatMap_def]

theorem certify {xs ms : List ℕ} {bs : List (List ℕ)}
    (data : bs.flatten = xs) (ok : matrix bs = ms) : maskList xs xs = ms := by
  rw [matrix_eq,data] at ok
  exact ok

end Erdos151.ActiveCuts.RowMasks.Color104
