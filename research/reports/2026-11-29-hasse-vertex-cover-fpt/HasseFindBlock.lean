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

theorem checkRank_runs (free : s (work 31) = []) (t : s (work 50) = []) (u : s (work 51) = [])
    (i j N : ℕ) (hi : i ≤ N) (target : s (work 53) = unary j) :
    RunsLE checkRank (withRank s i) (s[work 52 ↦ decide (i = j) :: s (work 52)]) (4*N+4) := by
  have cmp := cmpFlow_runs (X := work 31) (Y := work 53) (X' := work 50)
    (Y' := work 51) (R := work 52) (by constructor <;> decide) (· == .eq)
    (x := i) (y := j) (s := withRank s i) rfl target t u
  rw [compare_eq_eq] at cmp
  let z := (withRank s i)[work 52 ↦ decide (i = j) :: s (work 52)]
  have clear := Layout.dropU_runs (A := work 31) (s := z) (a := i) rfl
  refine ((cmp.le le_rfl).seq clear).congr rfl ?_ (by omega)
  funext q
  by_cases hq : q = work 31
  · subst q; exact free.symm
  simp [z,withRank,Function.update_apply,hq]

def retainTuple : Flow Reg :=
  Odometer.guard (work 52) (copyWord (work 3) (work 54) (work 50) (work 51))

theorem retainTuple_runs (t : s (work 50) = []) (u : s (work 51) = [])
    (b : Bool) (N : ℕ) (bound : (s (work 3)).length ≤ N) :
    RunsLE retainTuple (s[work 52 ↦ b :: s (work 52)])
      (if b then s[work 54 ↦ s (work 3) ++ s (work 54)] else s) (3*N+4) := by
  have test : execute (popCode (work 52)) (s[work 52 ↦ b :: s (work 52)]) = (some b,s) := by
    simp [popCode,execute]
  cases b with
  | true =>
    have copy := copyWord_runs (A := work 3) (B := work 54) (T := work 50) (T' := work 51)
      (by decide) t u
    exact (RunsLE.yes (q := .nop) test (copy.le le_rfl)).mono (by omega)
  | false =>
    exact (RunsLE.no (p := copyWord (work 3) (work 54) (work 50) (work 51))
      test (Runs.nop.le le_rfl)).mono (by omega)

def findStep : Flow Reg := .seq keepRank (.seq checkRank retainTuple)

def findStepCost (M r : ℕ) := keepCost M r + (4*(M+1)^r+4 + (3*(r*M+r)+4))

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

theorem findStep_runs (h : SweepReady M r s) (free : s (work 31) = [])
    (t : s (work 50) = []) (u : s (work 51) = [])
    (i j : ℕ) (hi : i < (M+1)^r) (hj : j < (M+1)^r)
    (a : deg (roundOffset M r i) ≤ M) (b : deg (roundOffset M r j) ≤ M)
    (target : s (work 53) = unary ((blocks M r).idxOf (roundOffset M r j))) :
    let v := visiting s (tuple M r i)
    RunsLE findStep v (if i = j then v[work 54 ↦ ulist (tuple M r i) ++ s (work 54)] else v)
      (findStepCost M r) := by
  intro v
  let rank := fun q => (blocks M r).idxOf (roundOffset M r q)
  have bound : rank i ≤ (M+1)^r :=
    (List.idxOf_lt_length_iff.mpr (blocks_mem.mpr a)).le.trans (bankOrder_length _ _ _)
  have cmp := checkRank_runs (s := v) free t u (rank i) (rank j) _ bound target
  have save := retainTuple_runs (s := v) t u (decide (rank i = rank j)) (r*M+r) (by
    change (ulist (tuple M r i)).length ≤ _
    rw [length_ulist,length_unrank]
    exact Nat.add_le_add_right (sum_tuple_le _ _ _) _)
  have e : rank i = rank j ↔ i = j := sameRank hi hj a b
  refine ((keepRank_runs h free i hi a).seq (cmp.seq save)).congr rfl ?_ le_rfl
  simp only [decide_eq_true_eq,e] <;> rfl

def findBlock : Flow Reg := bankSweep findStep

def findCost (M r : ℕ) := sweepTime M r (findStepCost M r)

theorem findBlock_runs (h : SweepReady M r s) (free : s (work 31) = [])
    (t : s (work 50) = []) (u : s (work 51) = []) (clear : s (work 54) = [])
    (x : Alphabet r → ℕ) (ok : deg x ≤ M) (target : s (work 53) = unary ((blocks M r).idxOf x)) :
    RunsLE findBlock s (s[work 54 ↦ ulist (digitsOf x)]) (findCost M r) := by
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
  have stop : v ((M+1)^r) = s[work 54 ↦ out] := if_pos hj
  have unchanged (i : ℕ) (ne : i ≠ j) : v (i+1) = v i := by
    unfold v
    by_cases past : j < i
    · rw [if_pos (show j < i+1 by omega),if_pos past]
    · rw [if_neg (show ¬ j < i+1 by omega),if_neg past]
  refine (bankSweep_runs (M := M) (r := r) (p := findStep) (c := findStepCost M r) v
    (fun i _ => ready i) ?_ ?_).congr start stop le_rfl
  · intro i hi good
    have keep (q : Reg) (ne : q ≠ work 54) : v i q = s q := by
      unfold v
      split <;> simp [ne]
    have step := findStep_runs (ready i) ((keep (work 31) (by decide)).trans free)
      ((keep (work 50) (by decide)).trans t) ((keep (work 51) (by decide)).trans u) i j hi hj good ok
      ((keep (work 53) (by decide)).trans target)
    refine RunsLE.congr step rfl ?_ le_rfl
    by_cases eq : i = j
    · subst i
      rw [if_pos (show j = j from rfl)]
      have before : v j = s := if_neg (lt_irrefl j)
      have after : v (j+1) = s[work 54 ↦ out] := if_pos (Nat.lt_succ_self j)
      rw [before,after,clear,List.append_nil]
      funext q
      by_cases hq : q = work 54
      · subst q; rfl
      simp [visiting,Function.update_apply,hq]
    · rw [if_neg eq,unchanged i eq]
  · intro i _ bad
    have ne : i ≠ j := by rintro rfl; contradiction
    exact unchanged i ne

end HasseCounting.Stack.SampleSweep.SystemTables
