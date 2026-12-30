import HasseBankOrder

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Odometer Routines Grid
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

/-- A descending slot counter on 34 leaves 27 free for reads of the old bank. -/
def emitBlock (kernel : Flow Reg) := Flow.seq (copyAll (work 10) (work 34) (work 35))
  (.loop (unitTop (work 34)) (.seq kernel (popWord pw tmp total (work 26) aux)))

structure EmitReady (s : Store Reg) (M W : ℕ) : Prop where
  slots : s (work 10) = unary M
  counter : s (work 34) = []
  spare : s (work 35) = []
  width : s pw = unary W
  temp : s tmp = []
  scratch : s aux = []
  result : s total = []

variable {M W c : ℕ} {kernel : Flow Reg} {s : Store Reg}

def pendingBlock (s : Store Reg) (W : ℕ) (values : Fin M → ℤ) (i : ℕ) :=
  s[work 26 ↦ cellWords W ((List.ofFn values).drop i) ++ s (work 26)]

def emitCost (M W c : ℕ) := 2*M+2+(M*(c+(4*W+3)+1)+1)

/-- A test for every slot, a final exit, and a word transfer only
after a successful test. Slots are visited in descending order. -/
def slotTicks (W : ℕ) (ticks : Fin M → ℕ) (i : ℕ) :=
  (if h : i < M then ticks ⟨i,h⟩ else 0) + (4*W+3) + 1

def emitTicks (W : ℕ) (ticks : Fin M → ℕ) :=
  2*M+2+((∑ i ∈ Finset.range M, slotTicks W ticks i)+1)

theorem emitTicks_le (W : ℕ) {ticks : Fin M → ℕ} (le : ∀ k, ticks k ≤ c) :
    emitTicks W ticks ≤ emitCost M W c := by
  unfold emitTicks emitCost
  refine Nat.add_le_add le_rfl (Nat.add_le_add_right ?_ 1)
  have eq : (∑ _i ∈ Finset.range M, (c+(4*W+3)+1)) = M*(c+(4*W+3)+1) := by
    simp only [Finset.sum_const,Finset.card_range,smul_eq_mul]
  refine le_trans (Finset.sum_le_sum ?_) eq.le
  intro i hi
  rw [slotTicks,dite_eq_left (Finset.mem_range.mp hi)]
  exact Nat.add_le_add_right (Nat.add_le_add_right (le _) _) _

theorem emitBlock_exact {ticks : Fin M → ℕ} (values : Fin M → ℤ) (h : EmitReady s M W)
    (solve : ∀ k : Fin M, let v := (pendingBlock s W values (k.val+1))[work 34 ↦ unary k.val]
      Runs kernel v (v[total ↦ enc W (values k)]) (ticks k)) :
    Runs (emitBlock kernel) s (pendingBlock s W values 0) (emitTicks W ticks) := by
  let v := fun i => pendingBlock s W values i
  have loop (i : ℕ) (hi : i ≤ M) :
      Runs (.loop (unitTop (work 34)) (.seq kernel (popWord pw tmp total (work 26) aux)))
        ((v i)[work 34 ↦ unary i]) (v 0) ((∑ j ∈ Finset.range i, slotTicks W ticks j)+1) := by
    induction i with
    | zero =>
      rw [Finset.range_zero,Finset.sum_empty,Nat.zero_add]
      apply Runs.exit
      have e : v 0 (work 34) = [] := h.counter
      simp [unitTop,execute,unary]
      rw [← e]
    | succ i ih =>
      let k : Fin M := ⟨i,hi⟩
      let u := (v (i+1))[work 34 ↦ unary i]
      have test : execute (unitTop (work 34)) ((v (i+1))[work 34 ↦ unary (i+1)]) =
          (some true,u) := by simp [unitTop,execute,unary_succ,u]
      have mv := popWord_runs (I := pw) (I' := tmp) (A := total) (B := work 26) (T := aux)
        (by decide) (enc W (values k)) List.nil (s := u[total ↦ enc W (values k)])
        (by simp) (by rw [enc_length]; exact h.width) h.temp h.scratch
      rw [enc_length] at mv
      have e : (u[total ↦ enc W (values k)])[total ↦ List.nil][work 26 ↦
          enc W (values k) ++ (u[total ↦ enc W (values k)]) (work 26)] =
          (v i)[work 34 ↦ unary i] := by
        have he : u total = [] := h.result
        simp only [Function.update_idem,Function.update_of_ne (by decide : work 26 ≠ total),
          ← he,Function.update_eq_self]
        funext x
        by_cases hx : x = work 26
        · subst x
          have lt : i < (List.ofFn values).length := by simpa using hi
          simp only [u,v,pendingBlock,List.drop_eq_getElem_cons lt]
          simp [cellWords,k]
        simp [u,v,pendingBlock,Function.update_apply,hx]
      rw [e] at mv
      refine (Runs.again test ((solve k).seq mv) (ih (by omega))).congr rfl ?_
      rw [Finset.sum_range_succ]
      simp only [slotTicks,dite_eq_left (show i < M from hi)]
      unfold k
      omega
  have copy := copyAll_runs (X := work 10) (Y := work 34) (T := work 35)
    (by decide) (by decide) (by decide) h.spare
  rw [h.slots,h.counter,List.append_nil,length_unary] at copy
  have start : v M = s := by
    have le : (List.ofFn values).length ≤ M := by simp
    simp only [v,pendingBlock,List.drop_eq_nil_of_le le]
    simp [cellWords]
  have run := loop M le_rfl
  rw [start] at run
  rw [show (unary M).reverse = unary M by simp [unary]] at copy
  exact copy.seq run

theorem emitBlock_runs (values : Fin M → ℤ) (h : EmitReady s M W)
    (solve : ∀ k : Fin M, let v := (pendingBlock s W values (k.val+1))[work 34 ↦ unary k.val]
      RunsLE kernel v (v[total ↦ enc W (values k)]) c) :
    RunsLE (emitBlock kernel) s (pendingBlock s W values 0) (emitCost M W c) := by
  classical
  simp only [RunsLE] at solve
  choose ticks le run using solve
  exact (emitBlock_exact (ticks := ticks) values h run).le (emitTicks_le W le)

end HasseCounting.Stack.SampleSweep
