import MathProofs.HasseJump.AnchorWindowCost
import MathProofs.HasseJump.AnchorReports

/-! # A single decision bit from a promised query

The input includes a unary prime, the deletion list and the optimum.
Only the deletion length is a parameter. The prime proof is erased.
-/

namespace HasseJump.AnchorOrder
open HasseTreedepth Param

abbrev PrimeQuery := {q : Batch.Tagged // q.1.Prime}

instance : Code PrimeQuery := Code.via Subtype.val Subtype.val_injective

noncomputable def divFour : ParamProblem where
  I := PrimeQuery
  size q := fours.size q.val.2 + q.val.1
  param q := fours.param q.val.2
  Yes q := q.val.1 ∣ countFour q.val.2

theorem divFour_size (q : PrimeQuery) : divFour.size q ≤ csize q := by
  have h : fours.size q.val.2 ≤ csize q.val.2 :=
    q.val.2.val.val.1.code.N_le_csize.trans (csize_fst_le q.val.2.val.val)
  change fours.size q.val.2 + q.val.1 ≤ q.val.1 + 1 + csize q.val.2 + 1
  omega

/-- The empty lift has one optimum. A fixed negative answer allows the
same Boolean combiner to deal with the two easy clique sizes. -/
noncomputable def emptyTest : PrimeQuery :=
  ⟨Batch.tagged (0,0,0,0,[]) 2,Nat.prime_two⟩

theorem emptyTest_no : ¬ divFour.Yes emptyTest := by
  let d : Data := (0,[],[])
  have empty : (Finset.univ : Finset (Fin (size d))) = ∅ := by
    ext i
    exact Fin.elim0 i
  change ¬ 2 ∣ Modulator.countTarget (query d)
  rw [query_count,empty,extCount_empty]
  decide

theorem emptyTest_param : divFour.param emptyTest = 0 := rfl

namespace Batch

noncomputable def primeAt (x : Batch) (h : 0 < x.2.1) (i : Fin x.1) : PrimeQuery :=
  ⟨tagged x (selected x.1 x.2.1 i),(selected_spec x.1 h).1 i⟩

noncomputable def primeList (x : Batch) (h : 0 < x.2.1) :=
  (List.finRange x.1).map (primeAt x h)

theorem primeList_length (x : Batch) (h : 0 < x.2.1) :
    (primeList x h).length = x.1 := by simp [primeList]

theorem primeList_val (x : Batch) (h : 0 < x.2.1) :
    (primeList x h).map Subtype.val = requests x := by
  rw [requests,← List.map_coe_finRange_eq_range]
  simp only [primeList,List.map_map] <;> rfl

theorem primeList_code (x : Batch) (h : 0 < x.2.1) :
    enc (primeList x h) = enc (requests x) := by
  rw [← primeList_val x h,enc_list,enc_list,List.map_map] <;> rfl

theorem primeList_param {x : Batch} {h : 0 < x.2.1} {q : PrimeQuery}
    (m : q ∈ primeList x h) : divFour.param q = 2*x.2.2.1 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact build_param (x.2.2.1,selected x.1 x.2.1 i,x.2.2.2)

end Batch
end HasseJump.AnchorOrder
