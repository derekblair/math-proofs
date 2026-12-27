import HasseMarkColumn

/-! Invert the bank rank with a bounded sweep. On each accepted tuple,
rank a copy and append the original digits only on equality. This also
works at dimension zero and with digit bound zero. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Arith Odometer CoMoMRecursiveEvaluator CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r : ℕ} {s : Store Reg}

def checkRank : Flow Reg :=
  .seq (cmpFlow (work 31) (work 53) (work 50) (work 51) (work 52) (· == .eq))
    (dropAll (work 31))

def checkRankTicks (i j : ℕ) := 3*min i j+3 + (i+1)

theorem checkRank_exact (free : s (work 31) = []) (t : s (work 50) = []) (u : s (work 51) = [])
    (i j : ℕ) (target : s (work 53) = unary j) :
    Runs checkRank (withRank s i) (s[work 52 ↦ decide (i = j) :: s (work 52)])
      (checkRankTicks i j) := by
  have cmp := cmpFlow_runs (X := work 31) (Y := work 53) (X' := work 50)
    (Y' := work 51) (R := work 52) (by constructor <;> decide) (· == .eq)
    (x := i) (y := j) (s := withRank s i) rfl target t u
  rw [compare_eq_eq] at cmp
  let z := (withRank s i)[work 52 ↦ decide (i = j) :: s (work 52)]
  have clear := Layout.dropU_exact (A := work 31) (s := z) (a := i) rfl
  refine (cmp.seq clear).congr ?_ rfl
  funext q
  by_cases hq : q = work 31
  · subst q; exact free.symm
  simp [z,withRank,Function.update_apply,hq]

theorem checkRank_runs (free : s (work 31) = []) (t : s (work 50) = []) (u : s (work 51) = [])
    (i j N : ℕ) (hi : i ≤ N) (target : s (work 53) = unary j) :
    RunsLE checkRank (withRank s i) (s[work 52 ↦ decide (i = j) :: s (work 52)]) (4*N+4) :=
  (checkRank_exact free t u i j target).le (by unfold checkRankTicks; omega)

def retainTuple : Flow Reg :=
  Odometer.guard (work 52) (copyWord (work 3) (work 54) (work 50) (work 51))

def retainTicks (b : Bool) (n : ℕ) := (if b then 3*n+3 else 0) + 1

theorem retainTuple_exact (t : s (work 50) = []) (u : s (work 51) = []) (b : Bool) :
    Runs retainTuple (s[work 52 ↦ b :: s (work 52)])
      (if b then s[work 54 ↦ s (work 3) ++ s (work 54)] else s)
      (retainTicks b (s (work 3)).length) := by
  have test : execute (popCode (work 52)) (s[work 52 ↦ b :: s (work 52)]) = (some b,s) := by
    simp [popCode,execute]
  cases b with
  | true =>
    have copy := copyWord_runs (A := work 3) (B := work 54) (T := work 50) (T' := work 51)
      (by decide) t u
    exact Runs.yes (q := .nop) test copy
  | false =>
    exact Runs.no (p := copyWord (work 3) (work 54) (work 50) (work 51)) test Runs.nop

theorem retainTuple_runs (t : s (work 50) = []) (u : s (work 51) = [])
    (b : Bool) (N : ℕ) (bound : (s (work 3)).length ≤ N) :
    RunsLE retainTuple (s[work 52 ↦ b :: s (work 52)])
      (if b then s[work 54 ↦ s (work 3) ++ s (work 54)] else s) (3*N+4) :=
  (retainTuple_exact t u b).le (by unfold retainTicks; split <;> omega)

def findStep : Flow Reg := .seq keepRank (.seq checkRank retainTuple)

def findStepCost (M r : ℕ) := keepCost M r + (4*(M+1)^r+4 + (3*(r*M+r)+4))

/-- Search by rank. All accepted tuples pay for the comparison and
only a match pays for copying its digits. -/
def findStepTicks (M r target i : ℕ) :=
  let n := (blocks M r).idxOf (roundOffset M r i)
  keepTicks M r i + (checkRankTicks n target +
    retainTicks (decide (n = target)) (ulist (tuple M r i)).length)

theorem findStepTicks_le (target i : ℕ) (a : deg (roundOffset M r i) ≤ M) :
    findStepTicks M r target i ≤ findStepCost M r := by
  have bound : (blocks M r).idxOf (roundOffset M r i) ≤ (M+1)^r :=
    (List.idxOf_lt_length_iff.mpr (blocks_mem.mpr a)).le.trans (bankOrder_length _ _ _)
  have := sum_tuple_le M r i
  simp only [findStepTicks,findStepCost,length_ulist,length_unrank]
  refine Nat.add_le_add (keepTicks_le M r i) (Nat.add_le_add ?_ ?_)
  · unfold checkRankTicks
    omega
  · unfold retainTicks
    split <;> omega

private theorem sameRank {i j : ℕ} (hi : i < (M+1)^r) (hj : j < (M+1)^r)
    (a : deg (roundOffset M r i) ≤ M) (b : deg (roundOffset M r j) ≤ M) :
    (blocks M r).idxOf (roundOffset M r i) =
      (blocks M r).idxOf (roundOffset M r j) ↔ i = j := by
  refine ⟨fun e => ?_,by rintro rfl; rfl⟩
  have x := List.getElem?_idxOf (blocks_mem.mpr a)
  have y := List.getElem?_idxOf (blocks_mem.mpr b)
  rw [e] at x
  have eq := congrArg digitsOf (Option.some.inj (x.symm.trans y))
  rw [roundDigits,roundDigits] at eq
  exact visits_injective hi hj eq

theorem findStep_exact (h : SweepReady M r s) (free : s (work 31) = [])
    (t : s (work 50) = []) (u : s (work 51) = [])
    (i j : ℕ) (hi : i < (M+1)^r) (hj : j < (M+1)^r)
    (a : deg (roundOffset M r i) ≤ M) (b : deg (roundOffset M r j) ≤ M)
    (target : s (work 53) = unary ((blocks M r).idxOf (roundOffset M r j))) :
    let v := visiting s (tuple M r i)
    Runs findStep v (if i = j then v[work 54 ↦ ulist (tuple M r i) ++ s (work 54)] else v)
      (findStepTicks M r ((blocks M r).idxOf (roundOffset M r j)) i) := by
  intro v
  let rank := fun q => (blocks M r).idxOf (roundOffset M r q)
  have cmp := checkRank_exact (s := v) free t u (rank i) (rank j) target
  have save := retainTuple_exact (s := v) t u (decide (rank i = rank j))
  have e : rank i = rank j ↔ i = j := sameRank hi hj a b
  refine ((keepRank_exact h free i hi a).seq (cmp.seq save)).congr ?_ rfl
  simp only [decide_eq_true_eq,e] <;> rfl

theorem findStep_runs (h : SweepReady M r s) (free : s (work 31) = [])
    (t : s (work 50) = []) (u : s (work 51) = [])
    (i j : ℕ) (hi : i < (M+1)^r) (hj : j < (M+1)^r)
    (a : deg (roundOffset M r i) ≤ M) (b : deg (roundOffset M r j) ≤ M)
    (target : s (work 53) = unary ((blocks M r).idxOf (roundOffset M r j))) :
    let v := visiting s (tuple M r i)
    RunsLE findStep v (if i = j then v[work 54 ↦ ulist (tuple M r i) ++ s (work 54)] else v)
      (findStepCost M r) :=
  (findStep_exact h free t u i j hi hj a b target).le (findStepTicks_le _ i a)

def findBlock : Flow Reg := bankSweep findStep

def findCost (M r : ℕ) := sweepTime M r (findStepCost M r)

def findBlockTicks (M r target : ℕ) := bankTicks M r (findStepTicks M r target)

theorem findBlockTicks_le (M r target : ℕ) : findBlockTicks M r target ≤ findCost M r :=
  bankTicks_le (cp := findStepTicks M r target) (fun i _ a => findStepTicks_le target i a)

theorem findBlock_exact (h : SweepReady M r s) (free : s (work 31) = [])
    (t : s (work 50) = []) (u : s (work 51) = []) (clear : s (work 54) = [])
    (x : Alphabet r → ℕ) (ok : deg x ≤ M) (target : s (work 53) = unary ((blocks M r).idxOf x)) :
    Runs findBlock s (s[work 54 ↦ ulist (digitsOf x)]) (findBlockTicks M r ((blocks M r).idxOf x)) := by
  obtain ⟨_,j,hj,rfl⟩ := (bankPrefix _).mp (blocks_mem.mpr ok)
  rw [roundDigits]
  let out := ulist (tuple M r j)
  let v := fun i => if j < i then s[work 54 ↦ out] else s
  have ready (i) : SweepReady M r (v i) := by
    unfold v
    split
    · refine ⟨h.empty,h.bound,h.count,?_⟩
      intro q lo hi
      have ne : q ≠ 54 := by omega
      simp [ne,h.scratch q lo hi]
    · exact h
  have start : v 0 = s := by simp [v]
  have stop : v ((M+1)^r) = s[work 54 ↦ out] := ite_eq_left hj
  have unchanged (i : ℕ) (ne : i ≠ j) : v (i+1) = v i := by
    unfold v
    by_cases past : j < i
    · rw [ite_eq_left (show j < i+1 by omega),ite_eq_left past]
    · rw [ite_eq_right (show ¬ j < i+1 by omega),ite_eq_right past]
  have sweep := bankSweep_exact (M := M) (r := r) (p := findStep)
    (c := findStepTicks M r ((blocks M r).idxOf (roundOffset M r j))) v
    (fun i _ => ready i) ?_ ?_
  · rw [start,stop] at sweep
    exact sweep
  · intro i hi good
    have keep (q : Reg) (ne : q ≠ work 54) : v i q = s q := by
      unfold v
      split <;> simp [ne]
    have step := findStep_exact (ready i) ((keep (work 31) (by decide)).trans free)
      ((keep (work 50) (by decide)).trans t) ((keep (work 51) (by decide)).trans u) i j hi hj good ok
      ((keep (work 53) (by decide)).trans target)
    refine Runs.congr step ?_ rfl
    by_cases eq : i = j
    · subst i
      rw [ite_eq_left (show j = j from rfl)]
      have before : v j = s := ite_eq_right (lt_irrefl j)
      have after : v (j+1) = s[work 54 ↦ out] := ite_eq_left (Nat.lt_succ_self j)
      rw [before,after,clear,List.append_nil]
      funext q
      by_cases hq : q = work 54
      · subst q; rfl
      simp [visiting,Function.update_apply,hq]
    · rw [ite_eq_right eq,unchanged i eq]
  · intro i _ bad
    have ne : i ≠ j := by rintro rfl; contradiction
    exact unchanged i ne

theorem findBlock_runs (h : SweepReady M r s) (free : s (work 31) = [])
    (t : s (work 50) = []) (u : s (work 51) = []) (clear : s (work 54) = [])
    (x : Alphabet r → ℕ) (ok : deg x ≤ M) (target : s (work 53) = unary ((blocks M r).idxOf x)) :
    RunsLE findBlock s (s[work 54 ↦ ulist (digitsOf x)]) (findCost M r) :=
  (findBlock_exact h free t u clear x ok target).le (findBlockTicks_le M r _)

end HasseCounting.Stack.SampleSweep.SystemTables
