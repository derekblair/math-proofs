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

theorem countDigit_runs (h : SweepReady M r s) (j i : ℕ) (hji : j < i) (hi : i < (M+1)^r) :
    RunsLE countDigit (atDigit (withRank s (partialRank M r j i)) M r i)
      (atDigit (withRank s (partialRank M r j (i+1))) M r i) (testCost M r + 2) := by
  let a := partialRank M r j i
  let v := atDigit (withRank s a) M r i
  let u := atDigit (withRank s (partialRank M r j (i+1))) M r i
  have hh := h.rank a
  have b := bounded_runs (D := work 3) (S := work 15) (T := work 13) (Mx := work 10)
    (S' := work 16) (M' := work 17) (R := work 18) (by decide)
    (p := put (work 31) true) (tuple M r i) M (s := v) (t := u) (cp := 1)
    rfl (hh.scratch 15 (by decide) (by decide)) (hh.scratch 13 (by decide) (by decide))
    hh.bound (hh.scratch 16 (by decide) (by decide)) (hh.scratch 17 (by decide) (by decide))
    ?_ ?_
  · apply b.mono
    have := sum_tuple_le M r i
    rw [length_unrank]
    unfold testCost
    omega
  · intro ok
    refine ((put_runs (work 31) true v).le le_rfl).congr rfl ?_ le_rfl
    unfold u
    rw [rankStep hji hi,roundDegree,ite_eq_left ok]
    funext x
    by_cases hx : x = work 31
    · subst x; rfl
    simp [atDigit,visiting,v,withRank,Function.update_apply,hx]
  · intro bad
    unfold u
    rw [rankStep hji hi,roundDegree,ite_eq_right bad,Nat.add_zero]

def rankCost (M r : ℕ) :=
  digitCost M r + (((M+1)^r*(offsetScanCost M r + 2)+1) + (r*M+r+1))

theorem rankRound (h : SweepReady M r s) (empty : s (work 31) = [])
    (j : ℕ) (hj : j < (M+1)^r) (ok : deg (roundOffset M r j) ≤ M) :
    RunsLE offsetRank (atDigit s M r j) (withRank s (partialRank M r j ((M+1)^r)))
      (rankCost M r) := by
  let N := (M+1)^r
  let v := fun i => withRank s (partialRank M r j i)
  let P := fun i => if i < N then atDigit (v i) M r i
    else (atDigit (v i) M r 0)[work 14 ↦ [true]]
  have loop (i : ℕ) (lo : j < i) (hi : i ≤ N) :
      RunsLE rankLoop (P i) (atDigit (v N) M r 0) ((N-i)*(offsetScanCost M r+2)+1) := by
    generalize hf : N-i = fuel
    induction fuel generalizing i with
    | zero =>
      have last : i = N := by omega
      subst i
      rw [Nat.zero_mul,Nat.zero_add]
      apply RunsLE.exit
      have he : atDigit (v N) M r 0 (work 14) = [] :=
        h.scratch 14 (by decide) (by decide)
      simp only [P,lt_irrefl,ite_false,running,execute,Function.update_self,List.head?_cons,
        List.tail_cons,Function.update_idem]
      rw [← he,Function.update_eq_self]
    | succ fuel ih =>
      have lt : i < N := by omega
      have he : atDigit (v i) M r i (work 14) = [] :=
        h.scratch 14 (by decide) (by decide)
      have e : execute (running (work 14)) (P i) = (some true,atDigit (v i) M r i) := by
        simp [P,lt,running,execute,he]
      have step : RunsLE advanceDigit (atDigit (v (i+1)) M r i) (P (i+1)) (digitCost M r) :=
        advance_runs (h.rank _) lt
      refine (RunsLE.again e ((countDigit_runs h j i lo lt).seq step)
        (ih (i+1) (by omega) lt (by omega))).mono ?_
      rw [Nat.succ_mul]
      unfold offsetScanCost
      omega
  have start : v (j+1) = s := by
    simp [v,withRank,partialRank,bankOrder,ok,← empty,unary]
  have d : RunsLE advanceDigit (atDigit (v (j+1)) M r j) (P (j+1)) (digitCost M r) :=
    advance_runs (h.rank _) hj
  rw [start] at d
  have drop := dropAll_eq (A := work 3) (ulist (tuple M r 0))
    (s := atDigit (v N) M r 0) rfl
  have eq : (atDigit (v N) M r 0)[work 3 ↦ []] = v N := by
    have he : v N (work 3) = [] := h.empty
    simp [atDigit,visiting,← he]
  rw [eq,length_ulist,length_unrank] at drop
  refine (d.seq ((loop (j+1) (by omega) hj).seq (drop.le le_rfl))).mono ?_
  unfold rankCost
  have hs := sum_tuple_le M r 0
  unfold N
  gcongr
  exact Nat.sub_le _ _

theorem offsetRank_runs (h : SweepReady M r s) (empty : s (work 31) = [])
    (a : Alphabet r → ℕ) (ok : deg a ≤ M) :
    RunsLE offsetRank (visiting s (digitsOf a))
      (withRank s ((bankOrder M r ((M+1)^r)).idxOf a)) (rankCost M r) := by
  obtain ⟨_,j,hj,rfl⟩ := (bankPrefix _).mp (bankComplete.mpr ok)
  rw [roundDigits]
  exact rankRound h empty j hj ok

end HasseCounting.Stack.SampleSweep
