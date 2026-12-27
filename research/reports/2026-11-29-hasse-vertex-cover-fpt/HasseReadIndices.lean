import HasseRowDecode
import HasseRowDotTime

/-! Read the actual indices of a coefficient or right side. The row
always occupies 54 and 55. Save the column on 57 and 58 for a coefficient,
or compute the population sum on a for a right side. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Arith Odometer CoMoMRecursiveEvaluator CoMoMSquareSystem CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r : ℕ} {s : Store Reg}

def savedColumn (s : Store Reg) (x : Unknown (Alphabet r) (Fin M)) :=
  s[work 57 ↦ ulist (digitsOf x.2.val)][work 58 ↦ unary x.1.val]

def decodedRow (s : Store Reg) (y : Row (Alphabet r) (Fin M)) :=
  let u := splitRow M r y
  decoded s u.1.val (rowTag M r u.2).val

theorem digitsSize (x : Alphabet r → ℕ) (ok : deg x ≤ M) :
    (ulist (digitsOf x)).length ≤ M+r := by
  obtain ⟨_,j,_,rfl⟩ := (bankPrefix _).mp (blocks_mem.mpr ok)
  rw [roundDigits,length_ulist,length_unrank,← roundDegree]
  exact Nat.add_le_add_right ok _

def saveColumn : Flow Reg :=
  .seq (moveWord (work 54) (work 57) (work 50)) (moveAll (work 55) (work 58))

def saveCost (M r : ℕ) := 2*(M+r)+2 + (M+1)

def saveColumnTicks (x : Unknown (Alphabet r) (Fin M)) :=
  2*(ulist (digitsOf x.2.val)).length+2 + (x.1.val+1)

theorem saveColumnTicks_le (x : Unknown (Alphabet r) (Fin M)) :
    saveColumnTicks x ≤ saveCost M r := by
  have len := digitsSize (M := M) x.2.val (by simpa using x.2.property)
  have := x.1.isLt
  unfold saveColumnTicks saveCost
  omega

theorem saveColumn_exact (h : DecodeReady M r s) (d : s (work 57) = []) (k : s (work 58) = [])
    (x : Unknown (Alphabet r) (Fin M)) :
    Runs saveColumn (decoded s x.2.val x.1.val) (savedColumn s x) (saveColumnTicks x) := by
  let xs := ulist (digitsOf x.2.val)
  let v := decoded s x.2.val x.1.val
  have mv := moveWord_runs (A := work 54) (B := work 57) (T := work 50)
    (by decide) xs (s := v) rfl h.left
  rw [show v (work 57) = [] from d,List.append_nil] at mv
  let u := v[work 54 ↦ []][work 57 ↦ xs]
  have tag := moveAll_eq (by decide : work 55 ≠ work 58) (unary x.1.val) (s := u) rfl
  rw [reverse_unary,length_unary,show u (work 58) = [] from k,List.append_nil] at tag
  refine (mv.seq tag).congr ?_ rfl
  funext q
  by_cases he : q = work 54
  · subst q; exact h.digits.symm
  by_cases ht : q = work 55
  · subst q; exact h.tag.symm
  simp [u,v,xs,decoded,savedColumn,Function.update_apply,he,ht]

theorem saveColumn_runs (h : DecodeReady M r s) (d : s (work 57) = []) (k : s (work 58) = [])
    (x : Unknown (Alphabet r) (Fin M)) :
    RunsLE saveColumn (decoded s x.2.val x.1.val) (savedColumn s x) (saveCost M r) :=
  (saveColumn_exact h d k x).le (saveColumnTicks_le x)

def readBoth : Flow Reg := .seq decodeColumn (.seq saveColumn decodeRow)

def bothCost (M r N : ℕ) := columnCost M r N + (saveCost M r + rowCost M r N)

def readBothTicks (p q : Fin (order M r)) :=
  decodeColumnTicks M r p.val +
    (saveColumnTicks ((columnIndex M r).symm p) + decodeRowTicks M r q.val)

theorem readBoth_exact (h : DecodeReady M r s) (d : s (work 57) = []) (k : s (work 58) = [])
    (pos : 0 < M) (p q : Fin (order M r)) (hp : s (work 40) = unary p.val)
    (hq : s (work 44) = unary q.val) :
    let x := (columnIndex M r).symm p
    let y := (rowIndex M r pos).symm q
    Runs readBoth s (decodedRow (savedColumn s x) y) (readBothTicks p q) := by
  intro x y
  have ready : DecodeReady M r (savedColumn s x) := by
    refine ⟨⟨h.empty,h.bound,h.count,?_⟩,h.rankEmpty,h.left,h.right,h.quotient,h.digits,h.tag,h.stride⟩
    intro i lo hi
    have n₁ : i ≠ 57 := by omega
    have n₂ : i ≠ 58 := by omega
    simp [savedColumn,n₁,n₂,h.scratch i lo hi]
  exact (decodeColumn_exact h p hp).seq ((saveColumn_exact h d k x).seq
    (decodeRow_exact ready pos q hq))

theorem readBoth_runs (h : DecodeReady M r s) (d : s (work 57) = []) (k : s (work 58) = [])
    (pos : 0 < M) (p q : Fin (order M r)) (hp : s (work 40) = unary p.val)
    (hq : s (work 44) = unary q.val) :
    let x := (columnIndex M r).symm p
    let y := (rowIndex M r pos).symm q
    RunsLE readBoth s (decodedRow (savedColumn s x) y) (bothCost M r (order M r)) :=
  (readBoth_exact h d k pos p q hp hq).le
    (Nat.add_le_add (decodeColumnTicks_le p)
      (Nat.add_le_add (saveColumnTicks_le ((columnIndex M r).symm p)) (decodeRowTicks_le pos q)))

def readRight : Flow Reg :=
  .seq decodeRow (.seq (copyWord (work 54) (work 3) (work 50) (work 51)) Dot.atOffset)

def rightCost (M r N c : ℕ) := rowCost M r N + (3*(M+r)+3 + c)

/-- The row offset must be copied before the dot routine consumes it.
Its length uses the row degree even though the dot indexes a column. -/
def readRightTicks (pos : 0 < M) (q : Fin (order M r)) (c : ℕ) :=
  let u := (splitRow M r ((rowIndex M r pos).symm q)).1
  decodeRowTicks M r q.val + (3*(ulist (digitsOf u.val)).length+3 + c)

theorem readRight_exact (h : DecodeReady M r s) (pos : 0 < M) (q : Fin (order M r))
    (hq : s (work 44) = unary q.val) (W c : ℕ) (sum : ℤ) :
    let y := (rowIndex M r pos).symm q
    let u := (splitRow M r y).1
    let v := decodedRow s y
    Runs Dot.atOffset (visiting v (digitsOf u.val)) (v[a ↦ enc W sum]) c →
    Runs readRight s (v[a ↦ enc W sum]) (readRightTicks pos q c) := by
  intro y u v dot
  have copy := copyWord_runs (A := work 54) (B := work 3) (T := work 50) (T' := work 51)
    (by decide) (s := v) h.left h.right
  rw [show v (work 3) = [] from h.empty,List.append_nil] at copy
  exact (decodeRow_exact h pos q hq).seq (copy.seq dot)

theorem readRight_runs (h : DecodeReady M r s) (pos : 0 < M) (q : Fin (order M r))
    (hq : s (work 44) = unary q.val) (W c : ℕ) (sum : ℤ) :
    let y := (rowIndex M r pos).symm q
    let u := (splitRow M r y).1
    let v := decodedRow s y
    RunsLE Dot.atOffset (visiting v (digitsOf u.val)) (v[a ↦ enc W sum]) c →
    RunsLE readRight s (v[a ↦ enc W sum]) (rightCost M r (order M r) c) := by
  intro y u v dot
  obtain ⟨n,le,run⟩ := dot
  have ok : deg u.val ≤ M := by simpa using u.property.le
  have bound := digitsSize u.val ok
  refine (readRight_exact h pos q hq W n sum run).le ?_
  change decodeRowTicks M r q.val + (3*(ulist (digitsOf u.val)).length+3+n) ≤ _
  unfold rightCost
  exact Nat.add_le_add (decodeRowTicks_le pos q) (Nat.add_le_add (by omega) le)

end HasseCounting.Stack.SampleSweep.SystemTables
