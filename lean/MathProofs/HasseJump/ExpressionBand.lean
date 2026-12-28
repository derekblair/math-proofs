import MathProofs.HasseJump.LinearTape

/-! # Using the numbered covers to choose a reusable palette

The spread is the bandwidth in the given numbering. The order of
introduction need not extend the poset. At distance one more than the
spread we can retire the previous owner of a colour.
-/

namespace HasseJump.Clique.Search.Band
open HasseTreedepth Param

variable (q : Poset)

def distance (i j : ℕ) :=
  bif entry (coverRows q.code) i j then (i-j) + (j-i) else 0

def row (i : ℕ) := maxList ((List.range q.code.N).map (distance q i))

def spread := maxList ((List.range q.code.N).map (row q))

theorem spread_le_iff (b : ℕ) :
    spread q ≤ b ↔ ∀ x y : Fin q.code.N, Covers q.code.rel x y →
      x.val ≤ y.val+b ∧ y.val ≤ x.val+b := by
  constructor
  · intro le x y h
    have a : distance q x.val y.val ≤ row q x.val :=
      le_maxList_of_mem (List.mem_map.mpr ⟨y.val,List.mem_range.mpr y.isLt,rfl⟩)
    have c : row q x.val ≤ spread q :=
      le_maxList_of_mem (List.mem_map.mpr ⟨x.val,List.mem_range.mpr x.isLt,rfl⟩)
    have d := a.trans (c.trans le)
    rw [distance,entry_coverRows,(coversB_eq_true _).mpr h,Bool.cond_true] at d
    omega
  · intro h
    apply maxList_le
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    apply maxList_le
    intro c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    let x : Fin q.code.N := ⟨i,List.mem_range.mp hi⟩
    let y : Fin q.code.N := ⟨j,List.mem_range.mp hj⟩
    change distance q x.val y.val ≤ b
    rw [distance,entry_coverRows]
    cases e : coversB q.code.rel x y with
    | false => exact Nat.zero_le _
    | true =>
      have := h x y ((coversB_eq_true _).mp e)
      rw [Bool.cond_true]
      omega

theorem spread_bound : spread q ≤ q.code.N - 1 := by
  refine (spread_le_iff q _).mpr fun x y _ => ?_
  omega

private theorem close {a b r : ℕ} (ab : a ≤ b+r) (ba : b ≤ a+r)
    (e : a % (r+1) = b % (r+1)) : a = b := by
  have ha := Nat.mod_add_div a (r+1)
  have hb := Nat.mod_add_div b (r+1)
  rcases lt_trichotomy (a / (r+1)) (b / (r+1)) with lt | eq | gt
  · have h := Nat.mul_le_mul_left (r+1) (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ] at h
    omega
  · rw [e,eq] at ha
    exact ha.symm.trans hb
  · have h := Nat.mul_le_mul_left (r+1) (Nat.succ_le_of_lt gt)
    rw [Nat.mul_succ] at h
    omega

def windows : Intervals (Fin q.code.N) (Fin (spread q+1)) where
  lo x := x.val
  hi x := x.val + spread q
  key x := ⟨x.val % (spread q+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
  nonempty _ := Nat.le_add_right _ _
  separate _ _ h g e := Fin.ext (close h g (congrArg Fin.val e))

/-- The sweep reads the cover matrix as a binary relation. -/
def graph : PosetCode := ⟨q.code.N,coversB q.code.rel⟩

theorem graph_iff (x y : Fin q.code.N) :
    (graph q).rel x y ↔ Covers q.code.rel x y := coversB_eq_true _

theorem supports : (windows q).Supports (graph q).rel :=
  fun x y h => (spread_le_iff q _).mp le_rfl x y ((graph_iff q x y).mp h)

end HasseJump.Clique.Search.Band
