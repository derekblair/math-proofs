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

def keepTicks (M r j : ℕ) :=
  let xs := tuple M r j
  3*(xs.sum+r)+3 + (rankRoundTicks M r j + 2*seekTicks xs r)

theorem keepTicks_le (M r j : ℕ) : keepTicks M r j ≤ keepCost M r := by
  have length := sum_tuple_le M r j
  have restore : seekTicks (tuple M r j) r ≤ r*(2*(r*M)+4)+r+2 := by
    refine (seekTicks_le (tuple M r j) r).trans
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left r ?_) r) 2)
    omega
  unfold keepTicks keepCost
  exact Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.add_le_add_right length r)) 3)
    (Nat.add_le_add (rankRoundTicks_le M r j) (Nat.mul_le_mul_left 2 restore))

theorem keepRank_exact (h : SweepReady M r s) (free : s (work 31) = [])
    (j : ℕ) (hj : j < (M+1)^r) (ok : deg (roundOffset M r j) ≤ M) :
    Runs keepRank (visiting s (tuple M r j))
      (withRank (visiting s (tuple M r j)) ((blocks M r).idxOf (roundOffset M r j)))
      (keepTicks M r j) := by
  let xs := tuple M r j
  let i := partialRank M r j ((M+1)^r)
  have len : xs.length = r := length_unrank _ _ _
  have copy := copyWord_runs (A := work 3) (B := work 19) (T := work 12) (T' := work 13)
    (by decide) (s := visiting s xs) (h.scratch 12 (by decide) (by decide))
    (h.scratch 13 (by decide) (by decide))
  have ready : SweepReady M r (parked s xs) := by
    refine ⟨h.empty,h.bound,h.count,?_⟩
    intro a lo hi
    have ne : a ≠ 19 := by omega
    simp [parked,ne,h.scratch a lo hi]
  have save : Runs (copyWord (work 3) (work 19) (work 12) (work 13))
      (visiting s xs) (visiting (parked s xs) xs) (3*(xs.sum+r)+3) := by
    refine copy.congr ?_ ?_
    · funext reg
      by_cases ha : reg = work 19
      · subst reg; rfl
      simp [visiting,parked,Function.update_apply,ha]
    · change 3*(ulist xs).length+3 = _
      rw [length_ulist,len]
  have scan := rankRound_exact ready free j hj ok
  have restore := recall_exact (h.rank i) xs len
  have swap : withRank (parked s xs) i = parked (withRank s i) xs := by
    funext reg
    by_cases ha : reg = work 31
    · subst reg; rfl
    by_cases hb : reg = work 19
    · subst reg; rfl
    simp [withRank,parked,ha,hb]
  rw [← swap] at restore
  refine (save.seq (scan.seq restore)).congr ?_ rfl
  change visiting (withRank s i) xs = withRank (visiting s xs) i
  funext reg
  by_cases ha : reg = work 31
  · subst reg; rfl
  simp [withRank,visiting,Function.update_apply,ha]

theorem keepRank_runs (h : SweepReady M r s) (free : s (work 31) = [])
    (j : ℕ) (hj : j < (M+1)^r) (ok : deg (roundOffset M r j) ≤ M) :
    RunsLE keepRank (visiting s (tuple M r j))
      (withRank (visiting s (tuple M r j)) ((blocks M r).idxOf (roundOffset M r j)))
      (keepCost M r) :=
  (keepRank_exact h free j hj ok).le (keepTicks_le M r j)

def compareColumn : Flow Reg :=
  .seq (copyAll (work 34) (work 49) (work 50)) <|
  .seq (Layout.mulU (work 31) (work 50) (work 10) (work 49) (work 51)) <|
  .seq (cmpFlow (work 40) (work 49) (work 50) (work 51) (work 52) (· == .eq))
    (.seq (dropAll (work 49)) (dropAll (work 31)))

def compareCost (M N : ℕ) :=
  2*M+2 + (Layout.mulUCost N M + (3*(N*M+M)+3 + (N*M+M+1 + (N+1))))

def compareTicks (M i k p : ℕ) :=
  let y := i*M+k
  2*k+2 + (Layout.mulUCost i M + (3*min p y+3 + (y+1 + (i+1))))

theorem compareTicks_le {i N : ℕ} (hi : i ≤ N) (k : Fin M) (p : ℕ) :
    compareTicks M i k.val p ≤ compareCost M N := by
  have hy : i*M+k.val ≤ N*M+M := Nat.add_le_add (Nat.mul_le_mul_right _ hi) k.isLt.le
  have hmin := (min_le_right p (i*M+k.val)).trans hy
  have hk' := k.isLt.le
  have mul : Layout.mulUCost i M ≤ Layout.mulUCost N M := by
    unfold Layout.mulUCost
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ hi) hi) 2
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hk') 2)
    (Nat.add_le_add mul (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hmin) 3)
      (Nat.add_le_add (Nat.add_le_add_right hy 1) (Nat.add_le_add_right hi 1))))

theorem compareColumn_exact (free : s (work 31) = []) (slots : s (work 10) = unary M)
    (a0 : s (work 49) = []) (b0 : s (work 50) = []) (c0 : s (work 51) = [])
    (k : Fin M) (hk : s (work 34) = unary k.val) (p : ℕ) (hp : s (work 40) = unary p)
    (i : ℕ) :
    Runs compareColumn (withRank s i)
      (s[work 52 ↦ decide (p = i*M+k.val) :: s (work 52)]) (compareTicks M i k.val p) := by
  let v := withRank s i
  let u := v[work 49 ↦ unary k.val]
  let y := i*M+k.val
  let t := v[work 49 ↦ unary y]
  let bit := decide (p = y)
  let z := t[work 52 ↦ bit :: s (work 52)]
  have copy := Layout.copyU_exact (X := work 34) (Y := work 49) (T := work 50)
    (by decide) (s := v) (x := k.val) (y := 0) hk a0 b0 rfl
  have mul := Layout.mulU_exact' (X := work 31) (X' := work 50) (Y := work 10)
    (Z := work 49) (T := work 51) (by decide) (s := u) (x := i) (y := M)
    (z := k.val) rfl b0 slots rfl c0 rfl
  have addr : u[work 49 ↦ unary y] = t := by
    unfold u t
    rw [Function.update_idem]
  have cmp := cmpFlow_runs (X := work 40) (Y := work 49) (X' := work 50)
    (Y' := work 51) (R := work 52) (by constructor <;> decide) (· == .eq)
    (x := p) (y := y) (s := t) hp rfl b0 c0
  rw [compare_eq_eq] at cmp
  have dropY := Layout.dropU_exact (A := work 49) (a := y) (s := z) rfl
  have dropI := Layout.dropU_exact (A := work 31) (a := i) (s := z[work 49 ↦ []]) rfl
  rw [addr] at mul
  refine (copy.seq (mul.seq (cmp.seq (dropY.seq dropI)))).congr ?_ rfl
  funext q
  by_cases hq : q = work 31
  · subst q; exact free.symm
  by_cases ht : q = work 49
  · subst q; exact a0.symm
  simp [z,t,v,withRank,bit,y,Function.update_apply,hq,ht]

theorem compareColumn_runs (free : s (work 31) = []) (slots : s (work 10) = unary M)
    (a0 : s (work 49) = []) (b0 : s (work 50) = []) (c0 : s (work 51) = [])
    (k : Fin M) (hk : s (work 34) = unary k.val) (p : ℕ) (hp : s (work 40) = unary p)
    (i N : ℕ) (hi : i ≤ N) :
    RunsLE compareColumn (withRank s i)
      (s[work 52 ↦ decide (p = i*M+k.val) :: s (work 52)]) (compareCost M N) :=
  (compareColumn_exact free slots a0 b0 c0 k hk p hp i).le (compareTicks_le hi k p)

def markColumn : Flow Reg := .seq keepRank compareColumn

def markCost (M r : ℕ) := keepCost M r + compareCost M ((M+1)^r)

/-- Compare the column counter with the compressed address. The cost
depends on the target tuple and slot and on the current column only. -/
def markTicks (M r j k p : ℕ) :=
  keepTicks M r j + compareTicks M ((blocks M r).idxOf (roundOffset M r j)) k p

theorem markColumn_exact (h : SweepReady M r (s[work 3 ↦ []])) (free : s (work 31) = [])
    (a0 : s (work 49) = []) (b0 : s (work 50) = []) (c0 : s (work 51) = [])
    (j : ℕ) (hj : j < (M+1)^r) (ok : deg (roundOffset M r j) ≤ M)
    (top : s (work 3) = ulist (tuple M r j)) (k : Fin M) (hk : s (work 34) = unary k.val)
    (p : ℕ) (hp : s (work 40) = unary p) :
    let i := (blocks M r).idxOf (roundOffset M r j)
    Runs markColumn s (s[work 52 ↦ decide (p = i*M+k.val) :: s (work 52)])
      (markTicks M r j k.val p) := by
  intro i
  have rank := keepRank_exact h free j hj ok
  have eq : visiting (s[work 3 ↦ []]) (tuple M r j) = s := by
    rw [visiting,Function.update_idem,← top,Function.update_eq_self]
  rw [eq] at rank
  exact rank.seq (compareColumn_exact free h.bound a0 b0 c0 k hk p hp i)

theorem markColumn_runs (h : SweepReady M r (s[work 3 ↦ []])) (free : s (work 31) = [])
    (a0 : s (work 49) = []) (b0 : s (work 50) = []) (c0 : s (work 51) = [])
    (j : ℕ) (hj : j < (M+1)^r) (ok : deg (roundOffset M r j) ≤ M)
    (top : s (work 3) = ulist (tuple M r j)) (k : Fin M) (hk : s (work 34) = unary k.val)
    (p : ℕ) (hp : s (work 40) = unary p) :
    let i := (blocks M r).idxOf (roundOffset M r j)
    RunsLE markColumn s (s[work 52 ↦ decide (p = i*M+k.val) :: s (work 52)])
      (markCost M r) := by
  intro i
  have bound : i ≤ (M+1)^r :=
    (List.idxOf_lt_length_iff.mpr (blocks_mem.mpr ok)).le.trans (bankOrder_length _ _ _)
  exact (markColumn_exact h free a0 b0 c0 j hj ok top k hk p hp).le
    (Nat.add_le_add (keepTicks_le M r j) (compareTicks_le bound k p))

end HasseCounting.Stack.SampleSweep.SystemTables
