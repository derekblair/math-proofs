import HasseBankOrder

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines Odometer CoMoMRecursiveEvaluator CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

/-- Count only the later accepted tuples. Since each block was prepended,
this is exactly the zero-based address of the requested block. -/
def countDigit := Odometer.bounded (work 3) (work 15) (work 13) (work 10)
  (work 16) (work 17) (work 18) (put (work 31) true)
def rankLoop := Flow.loop (running (work 14)) (.seq countDigit advanceDigit)
def offsetRank := Flow.seq advanceDigit (.seq rankLoop (dropAll (work 3)))

variable {M r : ℕ} {s : Store Reg}

def withRank (s : Store Reg) (a : ℕ) := s[work 31 ↦ unary a]

theorem SweepReady.rank (h : SweepReady M r s) (a : ℕ) : SweepReady M r (withRank s a) := by
  refine ⟨h.empty,h.bound,h.count,?_⟩
  intro i lo hi
  have ne : i ≠ 31 := by omega
  simp [withRank,ne,h.scratch i lo hi]

def partialRank (M r j i : ℕ) := (bankOrder M r i).idxOf (roundOffset M r j)

theorem rankStep {j i : ℕ} (hji : j < i) (hi : i < (M+1)^r) :
    partialRank M r j (i+1) = partialRank M r j i +
      (if deg (roundOffset M r i) ≤ M then 1 else 0) := by
  have ne : roundOffset M r i ≠ roundOffset M r j := by
    intro e
    have eq := congrArg digitsOf e
    rw [roundDigits,roundDigits] at eq
    exact hji.ne (visits_injective hi (hji.trans hi) eq).symm
  unfold partialRank
  rw [bankOrder]
  split <;> simp [ne]

theorem countDigit_exact (h : SweepReady M r s) (j i : ℕ) (hji : j < i) (hi : i < (M+1)^r) :
    Runs countDigit (atDigit (withRank s (partialRank M r j i)) M r i)
      (atDigit (withRank s (partialRank M r j (i+1))) M r i)
      (boundedTicks (tuple M r i) M 1) := by
  let a := partialRank M r j i
  let v := atDigit (withRank s a) M r i
  let u := atDigit (withRank s (partialRank M r j (i+1))) M r i
  have hh := h.rank a
  refine bounded_exact (D := work 3) (S := work 15) (T := work 13) (Mx := work 10)
    (S' := work 16) (M' := work 17) (R := work 18) (by decide)
    (p := put (work 31) true) (tuple M r i) M (s := v) (t := u) (cp := 1)
    rfl (hh.scratch 15 (by decide) (by decide)) (hh.scratch 13 (by decide) (by decide))
    hh.bound (hh.scratch 16 (by decide) (by decide)) (hh.scratch 17 (by decide) (by decide))
    ?_ ?_
  · intro ok
    refine (put_runs (work 31) true v).congr ?_ rfl
    unfold u
    rw [rankStep hji hi,roundDegree,ite_eq_left ok]
    funext x
    by_cases hx : x = work 31
    · subst x; rfl
    simp [atDigit,visiting,v,withRank,Function.update_apply,hx]
  · intro bad
    unfold u
    rw [rankStep hji hi,roundDegree,ite_eq_right bad,Nat.add_zero]

theorem countDigit_bound (M r i : ℕ) :
    boundedTicks (tuple M r i) M 1 ≤ testCost M r + 2 := by
  have := test_bound M r i
  unfold boundedTicks
  split <;> omega

theorem countDigit_runs (h : SweepReady M r s) (j i : ℕ) (hji : j < i) (hi : i < (M+1)^r) :
    RunsLE countDigit (atDigit (withRank s (partialRank M r j i)) M r i)
      (atDigit (withRank s (partialRank M r j (i+1))) M r i) (testCost M r + 2) :=
  (countDigit_exact h j i hji hi).le (countDigit_bound M r i)

def rankCost (M r : ℕ) :=
  digitCost M r + (((M+1)^r*(offsetScanCost M r + 2)+1) + (r*M+r+1))

/-- Skip the starting tuple's test. Every later tuple pays for a degree
test, a conditional push, a decrement and the loop guard. The final
guard observes the wrap and the cleanup drops the restored tuple. -/
def rankBodyTicks (M r i : ℕ) :=
  boundedTicks (tuple M r i) M 1 + decrementTicks (M+1) (tuple M r i)

def rankRoundTicks (M r j : ℕ) :=
  decrementTicks (M+1) (tuple M r j) +
    (((∑ k ∈ Finset.range ((M+1)^r - (j+1)), (rankBodyTicks M r (j+1+k) + 1)) + 1) +
      ((tuple M r 0).sum+r+1))

theorem rankRoundTicks_le (M r j : ℕ) : rankRoundTicks M r j ≤ rankCost M r := by
  unfold rankRoundTicks rankCost
  refine Nat.add_le_add (digit_bound _ _ _) (Nat.add_le_add (Nat.add_le_add_right ?_ 1)
    (Nat.add_le_add_right (Nat.add_le_add_right (sum_tuple_le M r 0) r) 1))
  let n := (M+1)^r - (j+1)
  have le : (∑ k ∈ Finset.range n, (rankBodyTicks M r (j+1+k) + 1)) ≤
      ∑ _k ∈ Finset.range n, (offsetScanCost M r + 2) := by
    apply Finset.sum_le_sum
    intro k _
    have a := countDigit_bound M r (j+1+k)
    have b := digit_bound M r (j+1+k)
    unfold rankBodyTicks offsetScanCost
    omega
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at le
  exact le.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

theorem rankRound_exact (h : SweepReady M r s) (empty : s (work 31) = [])
    (j : ℕ) (hj : j < (M+1)^r) (ok : deg (roundOffset M r j) ≤ M) :
    Runs offsetRank (atDigit s M r j) (withRank s (partialRank M r j ((M+1)^r)))
      (rankRoundTicks M r j) := by
  let N := (M+1)^r
  let n := N - (j+1)
  let v := fun i => withRank s (partialRank M r j i)
  let Q := fun i => atDigit (v i) M r i
  let P := fun i => if i < N then Q i else (atDigit (v i) M r 0)[work 14 ↦ [true]]
  have advance (i : ℕ) (hi : i < N) :
      Runs advanceDigit (atDigit (v (i+1)) M r i) (P (i+1))
        (decrementTicks (M+1) (tuple M r i)) :=
    advance_exact (h.rank _) hi
  have go (k : ℕ) (hk : k < n) :
      execute (running (work 14)) (P (j+1+k)) = (some true,Q (j+1+k)) := by
    have lt : j+1+k < N := by omega
    have he : Q (j+1+k) (work 14) = [] := h.scratch 14 (by decide) (by decide)
    simp [P,lt,running,execute,he]
  have body (k : ℕ) (hk : k < n) :
      Runs (.seq countDigit advanceDigit) (Q (j+1+k)) (P (j+1+(k+1)))
        (rankBodyTicks M r (j+1+k)) := by
    have lt : j+1+k < N := by omega
    rw [← Nat.add_assoc (j+1) k 1]
    exact (countDigit_exact h j (j+1+k) (by omega) lt).seq (advance _ lt)
  have stop : execute (running (work 14)) (P (j+1+n)) =
      (some false,atDigit (v N) M r 0) := by
    rw [show j+1+n = N by omega]
    have he : atDigit (v N) M r 0 (work 14) = [] :=
      h.scratch 14 (by decide) (by decide)
    simp only [P,lt_irrefl,ite_false,running,execute,Function.update_self,List.head?_cons,
      List.tail_cons,Function.update_idem]
    rw [← he,Function.update_eq_self]
  have loop := Runs.loop_of n (fun k => P (j+1+k)) (fun k => Q (j+1+k))
    (fun k => rankBodyTicks M r (j+1+k)) go body stop
  have start : v (j+1) = s := by
    simp [v,withRank,partialRank,bankOrder,ok,← empty,unary]
  have d := advance j hj
  rw [start] at d
  have drop := dropAll_eq (A := work 3) (ulist (tuple M r 0))
    (s := atDigit (v N) M r 0) rfl
  have eq : (atDigit (v N) M r 0)[work 3 ↦ []] = v N := by
    have he : v N (work 3) = [] := h.empty
    simp [atDigit,visiting,← he]
  rw [eq,length_ulist,length_unrank] at drop
  exact d.seq (loop.seq drop)

theorem rankRound (h : SweepReady M r s) (empty : s (work 31) = [])
    (j : ℕ) (hj : j < (M+1)^r) (ok : deg (roundOffset M r j) ≤ M) :
    RunsLE offsetRank (atDigit s M r j) (withRank s (partialRank M r j ((M+1)^r)))
      (rankCost M r) :=
  (rankRound_exact h empty j hj ok).le (rankRoundTicks_le M r j)

/-- Recover the round directly from its digits when the caller knows
only the offset, as in the right side of an equation. -/
def rankTicks (M : ℕ) (a : Alphabet r → ℕ) :=
  rankRoundTicks M r ((M+1)^r - 1 - Odometer.rank (M+1) (digitsOf a))

theorem rankTicks_le (M : ℕ) (a : Alphabet r → ℕ) : rankTicks M a ≤ rankCost M r :=
  rankRoundTicks_le _ _ _

theorem offsetRank_exact (h : SweepReady M r s) (empty : s (work 31) = [])
    (a : Alphabet r → ℕ) (ok : deg a ≤ M) :
    Runs offsetRank (visiting s (digitsOf a))
      (withRank s ((bankOrder M r ((M+1)^r)).idxOf a)) (rankTicks M a) := by
  obtain ⟨_,j,hj,rfl⟩ := (bankPrefix _).mp (bankComplete.mpr ok)
  unfold rankTicks
  rw [roundDigits,rank_unrank (M+1) r ((M+1)^r - 1 - j) (by omega),
    show (M+1)^r - 1 - ((M+1)^r - 1 - j) = j by omega]
  exact rankRound_exact h empty j hj ok

theorem offsetRank_runs (h : SweepReady M r s) (empty : s (work 31) = [])
    (a : Alphabet r → ℕ) (ok : deg a ≤ M) :
    RunsLE offsetRank (visiting s (digitsOf a))
      (withRank s ((bankOrder M r ((M+1)^r)).idxOf a)) (rankCost M r) :=
  (offsetRank_exact h empty a ok).le (rankTicks_le M a)

end HasseCounting.Stack.SampleSweep
