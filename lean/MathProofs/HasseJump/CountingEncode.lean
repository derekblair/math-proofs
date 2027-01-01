import MathProofs.HasseJump.CountingBinary

/-! # Writing an unpadded binary answer

The input is a natural leaf and a supplied upper bound on its bit length.
Each position records a digit and a flag indicating whether the position
is significant. In particular an internal zero survives the filter.
-/

namespace HasseJump.CountingEncode
open HasseTreedepth Param

def cell (z : ℕ × ℕ) : Bool × ℕ :=
  (decide (2^z.2 ≤ z.1), z.1 / 2^z.2 % 2)

def panel (z : ℕ × ℕ) :=
  (List.range z.2).map fun i => cell (z.1,i)

def collect (xs : List (Bool × ℕ)) := (xs.filter Prod.fst).map Prod.snd

def write (z : ℕ × ℕ) := collect (panel z)

def budget (z : ℕ × ℕ) := z.1.size + z.2

private theorem significant (a w : ℕ) (h : a.size ≤ w) :
    ((List.range w).filter fun i => decide (2^i ≤ a)) = List.range a.size := by
  induction w with
  | zero => simp [show a.size = 0 by omega]
  | succ w ih =>
    by_cases small : a.size ≤ w
    · rw [List.range_succ,List.filter_append,ih small]
      simp [not_le.mpr (Nat.size_le.mp small)]
    · rw [show w+1 = a.size by omega]
      refine List.filter_eq_self.mpr fun i hi => ?_
      rw [decide_eq_true_eq]
      exact le_of_not_gt fun lt => (not_le.mpr (List.mem_range.mp hi)) (Nat.size_le.mpr lt)

theorem write_eq (a w : ℕ) (h : a.size ≤ w) :
    write (a,w) = digits a.size 2 a := by
  simp only [write,collect,panel,cell,List.filter_map,List.map_map,Function.comp_def]
  rw [significant a w h]
  refine List.ext_getElem (by rw [List.length_map,List.length_range,digits_length])
    fun i _ hi => ?_
  have lt : i < a.size := by simpa only [digits_length] using hi
  rw [List.getElem_map,List.getElem_range,← List.getD_eq_getElem _ 0 hi,digits_getD _ _ _ _ lt]

theorem unpack_write (a w : ℕ) (h : a.size ≤ w) :
    AnchorOrder.Batch.unpack (write (a,w)) = a := by
  rw [write_eq a w h]
  exact AnchorOrder.Batch.unpack_digits _ _ (Nat.size_le.mp le_rfl)

theorem panel_size (z : ℕ × ℕ) : csize (panel z) ≤ 6*z.2 + 1 := by
  have small (u : Bool × ℕ) (hu : u ∈ panel z) : csize u ≤ 5 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    unfold cell
    dsimp only
    rw [csize_prod,csize_nat]
    have := csize_bool_le (decide (2^i ≤ z.1))
    omega
  have b := sum_map_le_of_mem (v := csize) small
  rw [csize_list]
  have len : (panel z).length = z.2 := by rw [panel,List.length_map,List.length_range]
  omega

theorem pts_collect {M : CostModel} : PTS M collect := by
  have test : PTS M fun z : Unit × Bool × ℕ => z.2.1 := PTS.snd.fst'
  exact (((PTS.const ()).pair PTS.ident).comp (PTS.filter test.1)).comp (PTS.map' PTS.snd)

end HasseJump.CountingEncode
