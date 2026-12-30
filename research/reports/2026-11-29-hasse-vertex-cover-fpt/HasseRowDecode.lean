import HasseBlockDecode

/-! For rows, use the strictly smaller degree bound during inversion.
Restore the slot count before returning to the equation routine. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Odometer CoMoMRecursiveEvaluator CoMoMContraction CoMoMSquareSystem
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r : ℕ} {s : Store Reg}

def lower (s : Store Reg) (M : ℕ) := s[work 10 ↦ unary (M-1)]

theorem DecodeReady.lowered (h : DecodeReady M r s) : DecodeReady (M-1) r (lower s M) := by
  refine ⟨⟨h.empty,rfl,h.count,?_⟩,h.rankEmpty,h.left,h.right,h.quotient,h.digits,h.tag,h.stride⟩
  intro q lo hi
  have ne : q ≠ 10 := by omega
  simp [lower,ne,h.scratch q lo hi]

def rowSetup : Flow Reg :=
  .seq (copyAll (work 44) (work 55) (work 50)) <|
  .seq (copyAll (work 11) (work 56) (work 50)) <|
  .seq (copyAll (work 10) (work 56) (work 50)) (drop (work 10))

def setupCost (M r N : ℕ) := 2*N+2 + (2*r+2 + (2*M+2 + 1))

theorem rowSetup_exact (h : DecodeReady M r s) (q : Fin (order M r))
    (hq : s (work 44) = unary q.val) :
    Runs rowSetup s (dividend (lower s M) q.val (M+r)) (setupCost M r q.val) := by
  let v := s[work 55 ↦ unary q.val]
  let u := v[work 56 ↦ unary r]
  let z := u[work 56 ↦ unary (M+r)]
  have a := Layout.copyU_exact (X := work 44) (Y := work 55) (T := work 50)
    (by decide) (s := s) (y := 0) hq h.tag h.left rfl
  have b := Layout.copyU_exact (X := work 11) (Y := work 56) (T := work 50)
    (by decide) (s := v) (x := r) (y := 0) h.count h.stride h.left rfl
  have c := Layout.copyU_exact (X := work 10) (Y := work 56) (T := work 50)
    (by decide) (s := u) (x := M) (y := r) h.bound rfl h.left rfl
  have d := drop_runs (work 10) z
  rw [show z (work 10) = unary M from h.bound,Layout.tail_unary] at d
  refine (a.seq (b.seq (c.seq d))).congr ?_ rfl
  funext i
  by_cases hi : i = work 10
  · subst i; rfl
  by_cases he : i = work 56
  · subst i; rfl
  simp [z,u,v,dividend,lower,Function.update_apply,hi,he]

theorem rowSetup_runs (h : DecodeReady M r s) (q : Fin (order M r))
    (hq : s (work 44) = unary q.val) :
    RunsLE rowSetup s (dividend (lower s M) q.val (M+r)) (setupCost M r (order M r)) :=
  (rowSetup_exact h q hq).le (by unfold setupCost; have := q.isLt; omega)

def decodeRow : Flow Reg := .seq rowSetup (.seq decodeBlock (put (work 10) true))

def rowCost (M r N : ℕ) := setupCost M r N + (decodeCost (M-1) r (M+r) + 1)

def decodeRowTicks (M r q : ℕ) :=
  setupCost M r q + (decodeBlockTicks (M-1) r (M+r) q + 1)

theorem decodeRowTicks_le (pos : 0 < M) (q : Fin (order M r)) :
    decodeRowTicks M r q.val ≤ rowCost M r (order M r) := by
  have lt := lt_of_lt_of_eq q.isLt (rowOrder M r pos).symm
  have stride : 0 < M+r := by omega
  have rank := (Nat.div_lt_iff_lt_mul stride).mpr lt
  have bound : q.val/(M+r) ≤ (M-1+1)^r := rank.le.trans (bankOrder_length _ _ _)
  unfold decodeRowTicks rowCost
  exact Nat.add_le_add (by unfold setupCost; have := q.isLt; omega)
    (Nat.add_le_add_right (decodeBlockTicks_le stride bound) 1)

theorem decodeRow_exact (h : DecodeReady M r s) (pos : 0 < M) (q : Fin (order M r))
    (hq : s (work 44) = unary q.val) :
    let x := (rowIndex M r pos).symm q
    let y := splitRow M r x
    Runs decodeRow s (decoded s y.1.val (rowTag M r y.2).val) (decodeRowTicks M r q.val) := by
  intro x y
  let k := rowTag M r y.2
  have ok : deg y.1.val ≤ M-1 := by
    have lt := lt_of_lt_of_eq y.1.property (Fintype.card_fin M)
    omega
  have eq : (blocks (M-1) r).idxOf y.1.val * (M+r) + k.val = q.val := by
    rw [← rowIndex_val pos x]
    exact congrArg Fin.val ((rowIndex M r pos).apply_symm_apply q)
  have run := decodeBlock_exact h.lowered y.1.val ok (M+r) k.val k.isLt
  rw [eq] at run
  let v := decoded (lower s M) y.1.val k.val
  have putM := put_runs (work 10) true v
  rw [show v (work 10) = unary (M-1) from rfl,← unary_succ,Nat.sub_add_cancel pos] at putM
  refine ((rowSetup_exact h q hq).seq (run.seq putM)).congr ?_ rfl
  funext i
  by_cases hi : i = work 10
  · subst i; exact h.bound.symm
  simp [v,k,decoded,lower,Function.update_apply,hi]

theorem decodeRow_runs (h : DecodeReady M r s) (pos : 0 < M) (q : Fin (order M r))
    (hq : s (work 44) = unary q.val) :
    let x := (rowIndex M r pos).symm q
    let y := splitRow M r x
    RunsLE decodeRow s (decoded s y.1.val (rowTag M r y.2).val) (rowCost M r (order M r)) :=
  (decodeRow_exact h pos q hq).le (decodeRowTicks_le pos q)

end HasseCounting.Stack.SampleSweep.SystemTables
