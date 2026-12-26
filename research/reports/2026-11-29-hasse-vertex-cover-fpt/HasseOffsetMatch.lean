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

theorem copyDigits_runs (p : MatchPorts s x y) :
    RunsLE copyDigits s (pairBits s (ulist (digitsOf y.val)) (ulist (digitsOf x.val)))
      (copyDigitsCost M r) := by
  have a1 := copyWord_runs (A := work 57) (B := work 62) (T := work 50) (T' := work 51)
    (by decide) p.t p.u
  rw [p.col,p.second,List.append_nil] at a1
  let v := s[work 62 ↦ ulist (digitsOf y.val)]
  have a2 := copyWord_runs (A := work 54) (B := work 61) (T := work 50) (T' := work 51)
    (by decide) (s := v) p.t p.u
  rw [show v (work 54) = ulist (digitsOf x.val) from p.row,
    show v (work 61) = [] from p.first,List.append_nil] at a2
  have col := digitsSize (M := M) y.val (by simpa using y.property)
  have row := digitsSize (M := M) x.val (by simpa using x.property.le)
  exact (a1.seq a2).le (by unfold copyDigitsCost; omega)

def matchCost (M r : ℕ) := M+r+1 + (M+r+1 + (M+r+1))

theorem compareDigits_runs (a0 : s (work 61) = []) (b0 : s (work 62) = [])
    (a b : Alphabet r → ℕ) (ha : deg a ≤ M) (hb : deg b ≤ M) :
    RunsLE matchBits (pairBits s (ulist (digitsOf a)) (ulist (digitsOf b)))
      (flag s (decide (digitsOf a = digitsOf b))) (matchCost M r) := by
  have run := matchBits_runs a0 b0 (ulist (digitsOf a)) (ulist (digitsOf b))
  have eq : decide (ulist (digitsOf a) = ulist (digitsOf b)) =
      decide (digitsOf a = digitsOf b) := decide_eq_decide.mpr ulist_injective.eq_iff
  rw [eq] at run
  have la := digitsSize a ha
  have lb := digitsSize b hb
  exact run.mono (by unfold matchCost; omega)

def directMatch := Flow.seq copyDigits matchBits

theorem directMatch_runs (p : MatchPorts s x y) :
    RunsLE directMatch s (flag s (decide (digitsOf y.val = digitsOf x.val)))
      (copyDigitsCost M r + matchCost M r) :=
  (copyDigits_runs p).seq (compareDigits_runs (M := M) p.first p.second y.val x.val
    (by simpa using y.property) (by simpa using x.property.le))

def shiftMatch : Flow Reg :=
  .seq copyDigits <|
  .seq (copyAll (work 11) (work 59) (work 50)) <|
  .seq (bumpFlow (work 61) (work 50) (work 59) (work 51) (work 56)) matchBits

def shiftMatchCost (M r : ℕ) :=
  copyDigitsCost M r + (2*r+2 + (2*(r*(2*M+3+1)+r+2)+r+2 + matchCost M r))

def shiftedMatch (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) (j : Alphabet r) : Bool :=
  decide (digitsOf y.val = bump (digitsOf x.val) (Exec.number r j).val)

theorem shiftMatch_runs (p : MatchPorts s x y) (j : Alphabet r)
    (tag : s (work 11) = unary (Exec.number r j).val) :
    RunsLE shiftMatch s (flag s (shiftedMatch x y j)) (shiftMatchCost M r) := by
  let k := (Exec.number r j).val
  let v := pairBits s (ulist (digitsOf y.val)) (ulist (digitsOf x.val))
  have cp := Layout.copyU_runs (X := work 11) (Y := work 59) (T := work 50)
    (by decide) (s := v) (x := k) (y := 0) tag p.index p.t rfl
  let u := v[work 59 ↦ unary k]
  have inc := bumpAt_runs x (X := work 61) (s := u) (by decide) j rfl rfl p.t p.u p.v
  have back : u[work 61 ↦ ulist (digitsOf (liftStep x j).val)][work 59 ↦ []] =
      pairBits s (ulist (digitsOf y.val)) (ulist (digitsOf (liftStep x j).val)) := by
    funext q
    by_cases h : q = work 59
    · subst q; exact p.index.symm
    by_cases g : q = work 61
    · subst q; rfl
    simp [u,v,pairBits,Function.update_apply,h,g]
  have cmp := compareDigits_runs (M := M) p.first p.second y.val (liftStep x j).val
    (by simpa using y.property) (by simpa using (liftStep x j).property)
  unfold shiftedMatch
  rw [bump_digits]
  have small : k ≤ r := (Exec.number r j).isLt.le
  exact ((copyDigits_runs p).seq (cp.seq ((inc.congr rfl back le_rfl).seq cmp))).mono
    (by unfold shiftMatchCost; omega)

end HasseCounting.Stack.SampleSweep.SystemTables
