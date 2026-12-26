import HasseColumnIndex
import HasseOffsetRank
import HasseOperandTime

/-! Rank the outer cell without consuming it. A single bit on stack 52
records whether the column counter names that cell. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Arith Odometer CoMoMRecursiveEvaluator CoMoMSquareSystem CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r : ℕ} {s : Store Reg}

def keepRank : Flow Reg :=
  .seq (copyWord (work 3) (work 19) (work 12) (work 13)) (.seq offsetRank recallTuple)

def keepCost (M r : ℕ) :=
  3*(r*M+r)+3 + (rankCost M r + 2*(r*(2*(r*M)+4)+r+2))

theorem keepRank_runs (h : SweepReady M r s) (free : s (work 31) = [])
    (j : ℕ) (hj : j < (M+1)^r) (ok : deg (roundOffset M r j) ≤ M) :
    RunsLE keepRank (visiting s (tuple M r j))
      (withRank (visiting s (tuple M r j)) ((blocks M r).idxOf (roundOffset M r j)))
      (keepCost M r) := by
  let xs := tuple M r j
  let i := partialRank M r j ((M+1)^r)
  have len : xs.length = r := length_unrank _ _ _
  have le : xs.sum ≤ r*M := sum_tuple_le _ _ _
  have copy := copyWord_runs (A := work 3) (B := work 19) (T := work 12) (T' := work 13)
    (by decide) (s := visiting s xs) (h.scratch 12 (by decide) (by decide))
    (h.scratch 13 (by decide) (by decide))
  have ready : SweepReady M r (parked s xs) := by
    refine ⟨h.empty,h.bound,h.count,?_⟩
    intro a lo hi
    have ne : a ≠ 19 := by omega
    simp [parked,ne,h.scratch a lo hi]
  have save : RunsLE (copyWord (work 3) (work 19) (work 12) (work 13))
      (visiting s xs) (visiting (parked s xs) xs) (3*(r*M+r)+3) := by
    refine (copy.le le_rfl).congr rfl ?_ ?_
    · funext a
      by_cases ha : a = work 19
      · subst a; rfl
      simp [visiting,parked,Function.update_apply,ha]
    · change 3*(ulist xs).length+3 ≤ _
      rw [length_ulist,len]
      omega
  have scan := rankRound ready free j hj ok
  have restore := recall_runs (h.rank i) xs len
  have swap : withRank (parked s xs) i = parked (withRank s i) xs := by
    funext a
    by_cases ha : a = work 31
    · subst a; rfl
    by_cases hb : a = work 19
    · subst a; rfl
    simp [withRank,parked,Function.update_apply,ha,hb]
  refine (save.seq (scan.seq (restore.congr swap.symm rfl le_rfl))).congr rfl ?_ ?_
  · change visiting (withRank s i) xs = withRank (visiting s xs) i
    funext a
    by_cases ha : a = work 31
    · subst a; rfl
    simp [withRank,visiting,Function.update_apply,ha]
  · unfold keepCost
    gcongr

def compareColumn : Flow Reg :=
  .seq (copyAll (work 34) (work 49) (work 50)) <|
  .seq (Layout.mulU (work 31) (work 50) (work 10) (work 49) (work 51)) <|
  .seq (cmpFlow (work 40) (work 49) (work 50) (work 51) (work 52) (· == .eq))
    (.seq (dropAll (work 49)) (dropAll (work 31)))

def compareCost (M N : ℕ) :=
  2*M+2 + (Layout.mulUCost N M + (3*(N*M+M)+3 + (N*M+M+1 + (N+1))))

theorem compareColumn_runs (free : s (work 31) = []) (slots : s (work 10) = unary M)
    (a0 : s (work 49) = []) (b0 : s (work 50) = []) (c0 : s (work 51) = [])
    (k : Fin M) (hk : s (work 34) = unary k.val) (p : ℕ) (hp : s (work 40) = unary p)
    (i N : ℕ) (hi : i ≤ N) :
    RunsLE compareColumn (withRank s i)
      (s[work 52 ↦ decide (p = i*M+k.val) :: s (work 52)]) (compareCost M N) := by
  let v := withRank s i
  let u := v[work 49 ↦ unary k.val]
  let y := i*M+k.val
  let t := v[work 49 ↦ unary y]
  let bit := decide (p = y)
  let z := t[work 52 ↦ bit :: s (work 52)]
  have copy := Layout.copyU_runs (X := work 34) (Y := work 49) (T := work 50)
    (by decide) (s := v) (x := k.val) (y := 0) hk a0 b0 rfl
  have mul := Layout.mulU_runs' (X := work 31) (X' := work 50) (Y := work 10)
    (Z := work 49) (T := work 51) (by decide) (s := u) (x := i) (y := M)
    (z := k.val) rfl b0 slots rfl c0 rfl
  have addr : u[work 49 ↦ unary y] = t := by
    unfold u t
    rw [Function.update_idem]
  have cmp := cmpFlow_runs (X := work 40) (Y := work 49) (X' := work 50)
    (Y' := work 51) (R := work 52) (by constructor <;> decide) (· == .eq)
    (x := p) (y := y) (s := t) hp rfl b0 c0
  rw [compare_eq_eq] at cmp
  have dropY := Layout.dropU_runs (A := work 49) (a := y) (s := z) rfl
  have dropI := Layout.dropU_runs (A := work 31) (a := i) (s := z[work 49 ↦ []]) rfl
  refine (copy.seq ((mul.congr rfl addr le_rfl).seq
    ((cmp.le le_rfl).seq (dropY.seq dropI)))).congr rfl ?_ ?_
  · funext q
    by_cases hq : q = work 31
    · subst q; exact free.symm
    by_cases ht : q = work 49
    · subst q; exact a0.symm
    simp [z,t,v,withRank,bit,y,Function.update_apply,hq,ht]
  · have hy : y ≤ N*M+M := Nat.add_le_add (Nat.mul_le_mul_right _ hi) k.isLt.le
    have hmin := (min_le_right p y).trans hy
    have hk' := k.isLt.le
    unfold compareCost Layout.mulUCost
    gcongr

def markColumn : Flow Reg := .seq keepRank compareColumn

def markCost (M r : ℕ) := keepCost M r + compareCost M ((M+1)^r)

theorem markColumn_runs (h : SweepReady M r (s[work 3 ↦ []])) (free : s (work 31) = [])
    (a0 : s (work 49) = []) (b0 : s (work 50) = []) (c0 : s (work 51) = [])
    (j : ℕ) (hj : j < (M+1)^r) (ok : deg (roundOffset M r j) ≤ M)
    (top : s (work 3) = ulist (tuple M r j)) (k : Fin M) (hk : s (work 34) = unary k.val)
    (p : ℕ) (hp : s (work 40) = unary p) :
    let i := (blocks M r).idxOf (roundOffset M r j)
    RunsLE markColumn s (s[work 52 ↦ decide (p = i*M+k.val) :: s (work 52)])
      (markCost M r) := by
  intro i
  have rank := keepRank_runs h free j hj ok
  have eq : visiting (s[work 3 ↦ []]) (tuple M r j) = s := by
    rw [visiting,Function.update_idem,← top,Function.update_eq_self]
  rw [eq] at rank
  have bound : i ≤ (M+1)^r :=
    (List.idxOf_lt_length_iff.mpr (blocks_mem.mpr ok)).le.trans (bankOrder_length _ _ _)
  exact rank.seq (compareColumn_runs free h.bound a0 b0 c0 k hk p hp i _ bound)

end HasseCounting.Stack.SampleSweep.SystemTables
