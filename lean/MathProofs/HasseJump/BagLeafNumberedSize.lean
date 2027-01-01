import MathProofs.HasseJump.BagLeafNumberedTime

/-! # Size of the explicit machine input

Each state has at most one terminal alternative, one per possible
unary predecessor and one per ordered pair. All identifiers are
positions in the original list, including when there are duplicates.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered
open HasseTreedepth Param Interior

variable {α β : Type} [Code β] {n : ℕ}

theorem map_bound (f : α → β) (L : List α) (b : ℕ) (h : ∀ x, csize (f x) ≤ b) :
    csize (L.map f) ≤ L.length * (b+1) + 1 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,csize_cons,List.length_cons,Nat.succ_mul]
    have := h x
    omega

theorem children_bound [DecidableEq α] (L : List α) (k : Kids α) :
    csize (children (fun x => L.idxOf x) k) ≤ 2*L.length + 5 := by
  have bound (x : α) : L.idxOf x ≤ L.length := List.idxOf_le_length
  cases k with
  | stop => simp [children]
  | one x =>
    have := bound x
    simp only [children,csize_cons,csize_nil,csize_nat]
    omega
  | two x y =>
    have := bound x
    have := bound y
    simp only [children,csize_cons,csize_nil,csize_nat]
    omega

theorem pairs_length (L R : List (Cell n)) :
    (L.flatMap fun x => R.map (Kids.two x)).length = L.length * R.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,
      Nat.add_comm]

def alternatives (m : ℕ) := m + m*m + 1

theorem options_length (L : List (Cell n)) : (options L).length = alternatives L.length := by
  rw [options,List.length_cons,List.length_append,List.length_map,pairs_length,alternatives]

def lineLimit (m : ℕ) := m + 1 + (alternatives m * (2*m+5+1) + 1) + 1

theorem line_bound (c : Config n) (L : List (Cell n)) (v : Cell n) :
    csize (line (system c L) (fun x => L.idxOf x) v) ≤ lineLimit L.length := by
  have count : ((system c L).rules v).length ≤ alternatives L.length :=
    (List.length_filter_le _ _).trans_eq (options_length L)
  have size := map_bound _ ((system c L).rules v) _ (children_bound L)
  rw [line,csize_prod,csize_nat,lineLimit]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right List.idxOf_le_length _)
    (size.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ count) _))) _

theorem compile_bound (c : Config n) (L : List (Cell n)) :
    csize (compile c L) ≤ L.length * (lineLimit L.length + 1) + 1 :=
  map_bound _ L _ (line_bound c L)

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered
