import HasseDigitMatch

/-! The coefficient tests use disposable copies. In particular a miss
leaves both original offsets available for the next coordinate. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Arith Odometer Routines Records CoMoMRecursiveEvaluator CoMoMSquareSystem CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r : ℕ} {s : Store Reg}
  {x : OffsetBelow (Alphabet r) (Fintype.card (Fin M))}
  {y : OffsetLE (Alphabet r) (Fintype.card (Fin M))}

structure MatchPorts (s : Store Reg)
    (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) : Prop where
  row : s (work 54) = ulist (digitsOf x.val)
  col : s (work 57) = ulist (digitsOf y.val)
  t : s (work 50) = []
  u : s (work 51) = []
  v : s (work 56) = []
  index : s (work 59) = []
  first : s (work 61) = []
  second : s (work 62) = []

def copyDigits : Flow Reg :=
  .seq (copyWord (work 57) (work 62) (work 50) (work 51))
    (copyWord (work 54) (work 61) (work 50) (work 51))

def copyDigitsCost (M r : ℕ) := 3*(M+r)+3 + (3*(M+r)+3)

def matchCost (M r : ℕ) := M+r+1 + (M+r+1 + (M+r+1))

def shiftMatchCost (M r : ℕ) :=
  copyDigitsCost M r + (2*r+2 + (2*(r*(2*M+3+1)+r+2)+r+2 + matchCost M r))

def compareDigitsTicks (a b : Alphabet r → ℕ) :=
  matchBitsTicks (ulist (digitsOf a)) (ulist (digitsOf b))

theorem compareDigitsTicks_le (a b : Alphabet r → ℕ) (ha : deg a ≤ M) (hb : deg b ≤ M) :
    compareDigitsTicks a b ≤ matchCost M r := by
  have la := digitsSize a ha
  have lb := digitsSize b hb
  exact (matchBitsTicks_le (ulist (digitsOf a)) (ulist (digitsOf b))).trans
    (by unfold matchCost; omega)

def copyDigitsTicks (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) :=
  3*(ulist (digitsOf y.val)).length+3 + (3*(ulist (digitsOf x.val)).length+3)

theorem copyDigitsTicks_le (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) : copyDigitsTicks x y ≤ copyDigitsCost M r := by
  have col := digitsSize (M := M) y.val (by simpa using y.property)
  have row := digitsSize (M := M) x.val (by simpa using x.property.le)
  unfold copyDigitsTicks copyDigitsCost
  omega

def directMatchTicks (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) := copyDigitsTicks x y + compareDigitsTicks y.val x.val

theorem directMatchTicks_le (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) :
    directMatchTicks x y ≤ copyDigitsCost M r + matchCost M r :=
  Nat.add_le_add (copyDigitsTicks_le x y) (compareDigitsTicks_le (M := M) y.val x.val
    (by simpa using y.property) (by simpa using x.property.le))

def shiftMatchTicks (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) (j : Alphabet r) :=
  copyDigitsTicks x y + (2*(Exec.number r j).val+2 +
    (bumpAtTicks x j + compareDigitsTicks y.val (liftStep x j).val))

theorem shiftMatchTicks_le (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) (j : Alphabet r) :
    shiftMatchTicks x y j ≤ shiftMatchCost M r :=
  Nat.add_le_add (copyDigitsTicks_le x y) (Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Exec.number r j).isLt.le) 2)
    (Nat.add_le_add (bumpAtTicks_le x j) (compareDigitsTicks_le (M := M) y.val (liftStep x j).val
      (by simpa using y.property) (by simpa using (liftStep x j).property))))

theorem copyDigits_exact (p : MatchPorts s x y) :
    Runs copyDigits s (pairBits s (ulist (digitsOf y.val)) (ulist (digitsOf x.val)))
      (copyDigitsTicks x y) := by
  have a1 := copyWord_runs (A := work 57) (B := work 62) (T := work 50) (T' := work 51)
    (by decide) p.t p.u
  rw [p.col,p.second,List.append_nil] at a1
  let v := s[work 62 ↦ ulist (digitsOf y.val)]
  have a2 := copyWord_runs (A := work 54) (B := work 61) (T := work 50) (T' := work 51)
    (by decide) (s := v) p.t p.u
  rw [show v (work 54) = ulist (digitsOf x.val) from p.row,
    show v (work 61) = [] from p.first,List.append_nil] at a2
  exact a1.seq a2

theorem copyDigits_runs (p : MatchPorts s x y) :
    RunsLE copyDigits s (pairBits s (ulist (digitsOf y.val)) (ulist (digitsOf x.val)))
      (copyDigitsCost M r) :=
  (copyDigits_exact p).le (copyDigitsTicks_le x y)

theorem compareDigits_exact (a0 : s (work 61) = []) (b0 : s (work 62) = [])
    (a b : Alphabet r → ℕ) :
    Runs matchBits (pairBits s (ulist (digitsOf a)) (ulist (digitsOf b)))
      (flag s (decide (digitsOf a = digitsOf b))) (compareDigitsTicks a b) := by
  have run := matchBits_exact a0 b0 (ulist (digitsOf a)) (ulist (digitsOf b))
  have eq : decide (ulist (digitsOf a) = ulist (digitsOf b)) =
      decide (digitsOf a = digitsOf b) := decide_eq_decide.mpr ulist_injective.eq_iff
  rw [eq] at run
  exact run

theorem compareDigits_runs (a0 : s (work 61) = []) (b0 : s (work 62) = [])
    (a b : Alphabet r → ℕ) (ha : deg a ≤ M) (hb : deg b ≤ M) :
    RunsLE matchBits (pairBits s (ulist (digitsOf a)) (ulist (digitsOf b)))
      (flag s (decide (digitsOf a = digitsOf b))) (matchCost M r) :=
  (compareDigits_exact a0 b0 a b).le (compareDigitsTicks_le a b ha hb)

def directMatch := Flow.seq copyDigits matchBits

theorem directMatch_exact (p : MatchPorts s x y) :
    Runs directMatch s (flag s (decide (digitsOf y.val = digitsOf x.val)))
      (directMatchTicks x y) :=
  (copyDigits_exact p).seq (compareDigits_exact p.first p.second y.val x.val)

theorem directMatch_runs (p : MatchPorts s x y) :
    RunsLE directMatch s (flag s (decide (digitsOf y.val = digitsOf x.val)))
      (copyDigitsCost M r + matchCost M r) :=
  (directMatch_exact p).le (directMatchTicks_le x y)

def shiftMatch : Flow Reg :=
  .seq copyDigits <|
  .seq (copyAll (work 11) (work 59) (work 50)) <|
  .seq (bumpFlow (work 61) (work 50) (work 59) (work 51) (work 56)) matchBits

def shiftedMatch (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) (j : Alphabet r) : Bool :=
  decide (digitsOf y.val = bump (digitsOf x.val) (Exec.number r j).val)

theorem shiftMatch_exact (p : MatchPorts s x y) (j : Alphabet r)
    (tag : s (work 11) = unary (Exec.number r j).val) :
    Runs shiftMatch s (flag s (shiftedMatch x y j)) (shiftMatchTicks x y j) := by
  let k := (Exec.number r j).val
  let v := pairBits s (ulist (digitsOf y.val)) (ulist (digitsOf x.val))
  have cp := Layout.copyU_exact (X := work 11) (Y := work 59) (T := work 50)
    (by decide) (s := v) (x := k) (y := 0) tag p.index p.t rfl
  let u := v[work 59 ↦ unary k]
  have inc := bumpAt_exact x (X := work 61) (s := u) (by decide) j rfl rfl p.t p.u p.v
  have back : u[work 61 ↦ ulist (digitsOf (liftStep x j).val)][work 59 ↦ []] =
      pairBits s (ulist (digitsOf y.val)) (ulist (digitsOf (liftStep x j).val)) := by
    funext q
    by_cases h : q = work 59
    · subst q; exact p.index.symm
    by_cases g : q = work 61
    · subst q; rfl
    simp [u,v,pairBits,Function.update_apply,h,g]
  have cmp := compareDigits_exact p.first p.second y.val (liftStep x j).val
  unfold shiftedMatch
  rw [bump_digits]
  exact (copyDigits_exact p).seq (cp.seq ((inc.congr back rfl).seq cmp))

theorem shiftMatch_runs (p : MatchPorts s x y) (j : Alphabet r)
    (tag : s (work 11) = unary (Exec.number r j).val) :
    RunsLE shiftMatch s (flag s (shiftedMatch x y j)) (shiftMatchCost M r) :=
  (shiftMatch_exact p j tag).le (shiftMatchTicks_le x y j)

end HasseCounting.Stack.SampleSweep.SystemTables
