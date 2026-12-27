import HasseEmitPair
import HasseRowIndex

/-! The scalar interface asks only for an ordinary entry and the
scaled right side of one row. Both routines return their word on a.
The choice of enumerations and the update of the two tables are fixed. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Arith Odometer CoMoMRecursiveEvaluator CoMoMSquareSystem CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {n M r w l c₁ c₂ : ℕ} {entry rhs : Flow Reg} {s : Store Reg}

def extendTable (f : Fin n → Fin n → ℤ) : Entries := fun q p =>
  if hq : q < n then
    if hp : p < n then f ⟨q,hq⟩ ⟨p,hp⟩ else 0
  else 0

theorem extendTable_val (f : Fin n → Fin n → ℤ) (q p : Fin n) :
    extendTable f q p = f q p := by
  rw [extendTable,dite_eq_left q.isLt,dite_eq_left p.isLt]

def ScalarStep (entry rhs : Flow Reg) (c₁ c₂ w : ℕ) (s : Store Reg)
    (A : Fin n → Fin n → ℤ) (R : Fin n → ℤ) : Prop :=
  ∀ p q : Fin n, ∀ c d xs ys : List Bool,
    let v := place s p q c d xs ys
    scalar entry c₁ (w+1) v (A q p) ∧ scalar rhs c₂ (w+1) v (R q)

theorem ScalarStep.records (j : ℕ) (hj : j < (M+1)^r) (ok : deg (roundOffset M r j) ≤ M)
    (k : Fin M) (h : SweepReady M r (s[work 3 ↦ []])) (scratch : Scratch s w l)
    (free : s (work 31) = []) (top : s (work 3) = ulist (tuple M r j))
    (hk : s (work 34) = unary k.val)
    {A : Fin (order M r) → Fin (order M r) → ℤ} {R : Fin (order M r) → ℤ}
    (step : ScalarStep entry rhs c₁ c₂ w s A R) :
    let x : Unknown (Alphabet r) (Fin M) := (k,⟨roundOffset M r j,by simpa using ok⟩)
    RecordStep (emitPair entry rhs) (pairCost M r (w+1) c₁ c₂) (order M r) w s
      (extendTable A)
      (extendTable fun q p => if (columnIndex M r).symm p = x then R q else A q p) := by
  intro x p hp q hq c d xs ys
  let P : Fin (order M r) := ⟨p,hp⟩
  let Q : Fin (order M r) := ⟨q,hq⟩
  let v := place s p q c d xs ys
  let word := enc (w+1) (A Q P)
  have ready : SweepReady M r (v[work 3 ↦ []]) := by
    refine ⟨rfl,h.bound,h.count,?_⟩
    intro b lo hi
    have cases' : b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 ∨ b = 16 ∨ b = 17 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.scratch _ lo hi
  have first := (step P Q c d xs ys).1
  have next : v[work 41 ↦ word ++ v (work 41)] = place s p q c d (word ++ xs) ys := by
    funext i
    by_cases hi : i = work 41
    · subst i; rfl
    simp [v,place,Function.update_apply,hi]
  have right : scalar rhs c₂ (w+1) (v[work 41 ↦ word ++ v (work 41)]) (R Q) := by
    rw [next]
    exact (step P Q c d (word ++ xs) ys).2
  have run := emitPair_runs (s := v) scratch.cell.left scratch.cell.temp scratch.temp ready free
    (scratch.high 49 (by decide)) (scratch.high 50 (by decide)) (scratch.high 51 (by decide))
    j hj ok top k hk p rfl (A Q P) (R Q) first right
  let B := fun i b => if (columnIndex M r).symm b = x then R i else A i b
  have eq : B Q P = if p = (blocks M r).idxOf (roundOffset M r j)*M+k.val then R Q else A Q P := by
    unfold B
    by_cases e : (columnIndex M r).symm P = x
    · rw [ite_eq_left e,ite_eq_left ((column_test P x).mpr e)]
    · rw [ite_eq_right e,ite_eq_right (mt (column_test P x).mp e)]
  change RunsLE _ v (place s p q c d (enc (w+1) (extendTable A Q P) ++ xs)
    (enc (w+1) (extendTable B Q P) ++ ys)) _
  rw [extendTable_val,extendTable_val,eq]
  refine RunsLE.congr run rfl ?_ le_rfl
  funext i
  by_cases hi : i = work 41
  · subst i; rfl
  by_cases hi' : i = work 42
  · subst i; rfl
  simp [v,place,Function.update_apply,hi,hi']

end HasseCounting.Stack.SampleSweep.SystemTables
