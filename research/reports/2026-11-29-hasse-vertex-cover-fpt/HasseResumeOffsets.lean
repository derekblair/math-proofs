import HasseSlotTraversal
import HasseBankSweep

namespace HasseCounting.Stack.SampleSweep
open Reg Odometer Routines CoMoMContraction
local notation:max v "[" k " ↦ " t "]" => Function.update v k t
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def advanceDigit := decrement (work 3) (work 12) (work 10) (work 13) (work 14)
def checkDigit := degreeTest (work 3) (work 15) (work 13) (work 10)
  (work 16) (work 17) (work 18)
def rejected : Code Reg Bool := .take (work 18) fun
  | some false => .jump true
  | _ => .jump false

/-- The last tuple is zero, so a rejected tuple can never wrap. -/
def skipRejected : Flow Reg := .loop rejected (.seq advanceDigit checkDigit)
def seekOffset : Flow Reg := .seq checkDigit skipRejected
def atDigit (s : Store Reg) (M r j : ℕ) := visiting s (tuple M r j)
def digitCost (M r : ℕ) := r*(2*(M+1)+6)+4
def testCost (M r : ℕ) := 6*(r*M)+2*r+6

variable {M r j : ℕ} {s : Store Reg}

theorem advance_exact (h : SweepReady M r s) (hj : j < (M+1)^r) :
    Runs advanceDigit (atDigit s M r j)
      (if j+1 < (M+1)^r then atDigit s M r (j+1)
       else (atDigit s M r 0)[work 14 ↦ [true]]) (decrementTicks (M+1) (tuple M r j)) := by
  have d := decrement_exact (D := work 3) (E := work 12) (B := work 10)
    (T := work 13) (F := work 14)
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide⟩ (M+1) (tuple M r j) (s := atDigit s M r j)
    rfl (h.scratch 12 (by decide) (by decide)) h.bound (h.scratch 13 (by decide) (by decide))
  have e : atDigit s M r j (work 14) = [] := h.scratch 14 (by decide) (by decide)
  rw [e,wraps_unrank (by omega)] at d
  refine d.congr ?_ rfl
  by_cases hj1 : j+1 < (M+1)^r
  · have hd : dec (M+1) (tuple M r j) = tuple M r (j+1) := by
      rw [dec_unrank (by omega) (by omega)]
      congr 1
    rw [hd]
    have hn : (M+1)^r-1-j ≠ 0 := by omega
    have hf := h.scratch 14 (by decide) (by decide)
    simp [atDigit,visiting,hn,hj1,← hf]
  · have hz : (M+1)^r-1-j = 0 := by omega
    simp [atDigit,visiting,tuple,hj1,hz,dec_unrank_zero' (show 0 < (M+1)^r by omega)]

theorem digit_bound (M r j : ℕ) :
    decrementTicks (M+1) (tuple M r j) ≤ digitCost M r := by
  have h := decrementTicks_le (M+1) (tuple M r j)
  rw [length_unrank] at h
  exact h

theorem advance_runs (h : SweepReady M r s) (hj : j < (M+1)^r) :
    RunsLE advanceDigit (atDigit s M r j)
      (if j+1 < (M+1)^r then atDigit s M r (j+1)
       else (atDigit s M r 0)[work 14 ↦ [true]]) (digitCost M r) := by
  exact (advance_exact h hj).le (digit_bound M r j)

def tested (s : Store Reg) (M r j : ℕ) :=
  (atDigit s M r j)[work 18 ↦ decide ((tuple M r j).sum ≤ M) :: s (work 18)]

theorem check_exact (h : SweepReady M r s) (j : ℕ) :
    Runs checkDigit (atDigit s M r j) (tested s M r j) (degreeTicks (tuple M r j) M) := by
  exact degreeTest_exact (D := work 3) (S := work 15) (T := work 13) (Mx := work 10)
    (S' := work 16) (M' := work 17) (R := work 18) (by decide) (tuple M r j) M
    (s := atDigit s M r j) rfl (h.scratch 15 (by decide) (by decide))
    (h.scratch 13 (by decide) (by decide)) h.bound (h.scratch 16 (by decide) (by decide))
    (h.scratch 17 (by decide) (by decide))

theorem test_bound (M r j : ℕ) : degreeTicks (tuple M r j) M ≤ testCost M r := by
  apply (degreeTicks_le _ _).trans
  rw [length_unrank]
  unfold testCost
  have := sum_tuple_le M r j
  omega

theorem check_runs (h : SweepReady M r s) (j : ℕ) :
    RunsLE checkDigit (atDigit s M r j) (tested s M r j) (testCost M r) := by
  exact (check_exact h j).le (test_bound M r j)

def offsetScanCost (M r : ℕ) := digitCost M r + testCost M r + 1

/-- Every candidate pays a rejection test and a decrement. Only accepted
tuples issue a block and subsequently test for wrap in the continuation. -/
def fillPrefix (M r : ℕ) (c : ℕ → ℕ) (j : ℕ) :=
  ∑ i ∈ Finset.range j, (degreeTicks (tuple M r i) M + 1 +
    decrementTicks (M+1) (tuple M r i) + (if (tuple M r i).sum ≤ M then c i + 1 else 0))

theorem seekOffset_exact (v : ℕ → Store Reg)
    (ready : ∀ i ≤ (M+1)^r, SweepReady M r (v i))
    (skip : ∀ i < (M+1)^r, ¬ deg (roundOffset M r i) ≤ M → v (i+1) = v i)
    (hj : j < (M+1)^r) (c : ℕ → ℕ) :
    ∃ k a, j ≤ k ∧ k < (M+1)^r ∧ deg (roundOffset M r k) ≤ M ∧
      Runs seekOffset (atDigit (v j) M r j) (atDigit (v k) M r k) a ∧
      fillPrefix M r c j + a + c k + decrementTicks (M+1) (tuple M r k) + 1 =
        fillPrefix M r c (k+1) ∧ a ≤ testCost M r + ((k-j)*offsetScanCost M r + 1) := by
  have loop (i : ℕ) (hi : i < (M+1)^r) :
      ∃ k a, i ≤ k ∧ k < (M+1)^r ∧ deg (roundOffset M r k) ≤ M ∧
        Runs skipRejected (tested (v i) M r i) (atDigit (v k) M r k) a ∧
        fillPrefix M r c i + degreeTicks (tuple M r i) M + a + c k +
          decrementTicks (M+1) (tuple M r k) + 1 = fillPrefix M r c (k+1) ∧
        a ≤ (k-i)*offsetScanCost M r + 1 := by
    generalize hf : (M+1)^r-i = fuel
    induction fuel generalizing i with
    | zero => omega
    | succ fuel ih =>
      by_cases hd : (tuple M r i).sum ≤ M
      · refine ⟨i,1,le_rfl,hi,by rwa [roundDegree],?_,?_,by omega⟩
        · apply Runs.exit
          simp [rejected,execute,tested,hd,atDigit,visiting]
        · unfold fillPrefix
          rw [Finset.sum_range_succ,ite_eq_left hd]
          omega
      have more : i+1 < (M+1)^r := by
        by_contra bad
        have hz : (M+1)^r-1-i = 0 := by omega
        simp [tuple,hz,unrank_zero] at hd
      obtain ⟨k,a,hk,lt,ok,rest,eq,le⟩ := ih (i+1) more (by omega)
      have d := advance_exact (ready i hi.le) hi
      rw [ite_eq_left more] at d
      have he := skip i hi (by rwa [roundDegree])
      rw [he] at rest
      have e : execute rejected (tested (v i) M r i) = (some true,atDigit (v i) M r i) := by
        simp [rejected,execute,tested,hd,atDigit,visiting]
      refine ⟨k,_,by omega,lt,ok,Runs.again e (d.seq (check_exact (ready i hi.le) (i+1))) rest,?_,?_⟩
      · have price : fillPrefix M r c (i+1) = fillPrefix M r c i +
            (degreeTicks (tuple M r i) M + 1 + decrementTicks (M+1) (tuple M r i)) := by
          unfold fillPrefix
          rw [Finset.sum_range_succ,ite_eq_right hd]
          rfl
        omega
      · rw [show k-i = k-(i+1)+1 by omega,Nat.succ_mul]
        have bd : decrementTicks (M+1) (tuple M r i) + degreeTicks (tuple M r (i+1)) M + 1 ≤
            offsetScanCost M r :=
          Nat.add_le_add_right (Nat.add_le_add (digit_bound _ _ _) (test_bound _ _ _)) 1
        omega
  obtain ⟨k,a,hk,lt,ok,rest,eq,le⟩ := loop j hj
  exact ⟨k,_,hk,lt,ok,(check_exact (ready j hj.le) j).seq rest,by omega,
    Nat.add_le_add (test_bound _ _ _) le⟩

theorem seek_runs (v : ℕ → Store Reg)
    (ready : ∀ i ≤ (M+1)^r, SweepReady M r (v i))
    (skip : ∀ i < (M+1)^r, ¬ deg (roundOffset M r i) ≤ M → v (i+1) = v i)
    (hj : j < (M+1)^r) :
    ∃ k, j ≤ k ∧ k < (M+1)^r ∧ deg (roundOffset M r k) ≤ M ∧
      RunsLE seekOffset (atDigit (v j) M r j) (atDigit (v k) M r k)
        (testCost M r + ((k-j)*offsetScanCost M r + 1)) := by
  obtain ⟨k,_,hk,lt,ok,run,_,le⟩ := seekOffset_exact v ready skip hj (fun _ => 0)
  exact ⟨k,hk,lt,ok,run.le le⟩

end HasseCounting.Stack.SampleSweep
