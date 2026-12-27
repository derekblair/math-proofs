import MathProofs.HasseJump.CountDistinct
import MathProofs.HasseJump.CountTemplateWidth

/-! # Enumerating numerical targets without fixing a word length

The list order matters for the compiler's addresses. Scanning backwards
and keeping the last occurrence gives the same list as pruning after
decoding, even when equal scores have different amounts of zero padding.
-/

namespace HasseJump.CountProgram.Targets
open Binary (Word Rows value)
open HasseTreedepth Param

def numericEq (x y : Word) : Bool :=
  (Binary.scan x y (Binary.width x y)).2.2 &&
    (Binary.scan y x (Binary.width y x)).2.2

private theorem scan_iff (x y : Word) :
    (Binary.scan x y (Binary.width x y)).2.2 = true ↔ value x ≤ value y := by
  rw [Binary.scan_le,Binary.width,Binary.low,Binary.low,
    List.take_of_length_le (le_max_left x.length y.length),
    List.take_of_length_le (le_max_right x.length y.length)]

theorem numericEq_iff (x y : Word) : numericEq x y = true ↔ value x = value y := by
  rw [numericEq,Bool.and_eq_true,scan_iff,scan_iff]
  exact ⟨fun h => le_antisymm h.1 h.2,fun h => ⟨h.le,h.ge⟩⟩

theorem pts_numericEq {M : CostModel} :
    PTS M fun q : Word × Word => numericEq q.1 q.2 := by
  have swap : PTS M fun q : Word × Word => (q.2,q.1) := PTS.snd.pair PTS.fst
  exact Binary.pts_scan.snd'.snd'.and' (swap.comp Binary.pts_scan).snd'.snd'

private abbrev Entry := State × Word

private def key (x : Entry) : Sheets.Row := (x.1,(value x.2 : ℤ))

private def same (x y : Entry) := stateEq x.1 y.1 && numericEq x.2 y.2

private theorem same_iff (x y : Entry) : same x y = true ↔ key x = key y := by
  simp [same,stateEq_iff,numericEq_iff,key]

def uniqueRows (t : Rows) : Rows := Distinct.keep same t

private theorem unique_map (t : Rows) : (uniqueRows t).map key = (t.map key).dedup :=
  Distinct.decode same key same_iff t

theorem unique_spec (t : Rows) :
    (uniqueRows t).map (fun e => (e.1,(value e.2 : ℤ))) =
      Sheets.targetList (Binary.decode t) := by
  rw [Sheets.targetList,Binary.decode,List.map_map]
  exact unique_map t

/-- The unconditioned optimum can be read from the retained words. -/
theorem value_best_unique (t : Rows) :
    value (Binary.best ((uniqueRows t).map Prod.snd)) = Frontier.score (Binary.decode t) := by
  have numbers (xs : Rows) :
      (xs.map Prod.snd).map value = (xs.map key).map (fun r => r.2.toNat) := by
    simp only [List.map_map,Function.comp_def,key,Int.toNat_natCast]
  have decoded : (Binary.decode t).map Prod.snd = (t.map Prod.snd).map value := by
    simp only [Binary.decode,List.map_map,Function.comp_def]
  have mem (n : ℕ) : n ∈ ((uniqueRows t).map Prod.snd).map value ↔
      n ∈ ((Binary.decode t).map Prod.snd).toFinset := by
    rw [List.mem_toFinset,decoded,numbers,numbers,unique_map]
    simp only [List.mem_map,List.mem_dedup]
  rw [Binary.value_best,Frontier.score]
  exact le_antisymm (maxList_le fun n h => Finset.le_sup (f := id) ((mem n).mp h))
    (Finset.sup_le fun n h => le_maxList_of_mem ((mem n).mpr h))

theorem pts_unique {M : CostModel} : PTS M uniqueRows := by
  refine Distinct.pts_keep same ?_
  exact (pts_stateEq PTS.fst.fst' PTS.snd.fst').and'
    ((PTS.fst.snd'.pair PTS.snd.snd').comp pts_numericEq)

end HasseJump.CountProgram.Targets
