import HasseFrameWidth
import HassePointStack

/-! A single point kernel is reused for all accepted samples. -/
namespace HasseCounting.Stack.SampleSweep
open Arith Routines

inductive Reg
  | a | b | c | d | e | f | g
  | pw | base | point | save | one | z | tmp | aux | total
  | source | idx | den | tab | samples | mask | grid
  | size | core | counts | work (i : Fin 512)
  deriving DecidableEq, Fintype

open Reg
def alu : Wiring Reg := ⟨a,b,c,d,e,f,g⟩
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

structure Context where
  h : ℕ
  n : ℕ
  census : List ℕ

def bank (u : Context) (W k : ℕ) (ts : List ℕ) (out : List Bool) : Store Reg
  | .pw => unary W
  | .size => unary u.n
  | .core => unary u.h
  | .counts => ulist u.census
  | .samples => ulist ts
  | .tab => out
  | .idx => unary k
  | _ => List.nil

def Kernel (p : Flow Reg) (u : Context) (W k : ℕ) (ts : List ℕ) (num : ℕ → ℤ)
    (B : ℕ) : Prop :=
  ∀ t ∈ ts, ∀ rest out,
    let v := bank u W k rest out
    RunsLE p (v[point ↦ unary t][z ↦ enc W t])
      (v[z ↦ enc W t][total ↦ enc W (num t)]) B

def emit (p : Flow Reg) : Flow Reg :=
  .seq (moveRun samples point) <|
  .seq (natWordFlow alu pw base point save one z tmp aux) <|
  .seq p <| .seq (moveWord total tab tmp) (moveWord z tab tmp)

def overhead (w t : ℕ) :=
  (t+1) + (t*(9*(w+1)+10) + t + 7*w + 16) + 2*(2*(w+1)+2)

def record (W : ℕ) (num : ℕ → ℤ) (t : ℕ) := enc W t ++ enc W (num t)

variable {p : Flow Reg} {u : Context} {w k B : ℕ} {num : ℕ → ℤ} {ts : List ℕ}

local macro "clear_unit" : tactic => `(tactic| (
  intro A hA
  simp [Wiring.list, alu] at hA
  rcases hA with h|h|h|h|h|h|h <;> subst A <;> rfl))

/-- The two moves and the conversion to a word add an exact charge
around a kernel invocation in its actual table context. -/
theorem emit_exact (t : ℕ) (rest : List ℕ) (out : List Bool) {ticks : ℕ}
    (run :
      let v := bank u (w+1) k rest out
      Runs p (v[point ↦ unary t][z ↦ enc (w+1) t])
        (v[z ↦ enc (w+1) t][total ↦ enc (w+1) (num t)]) ticks) :
    Runs (emit p) (bank u (w+1) k (t::rest) out)
      (bank u (w+1) k rest (record (w+1) num t ++ out)) (overhead w t + ticks) := by
  let v := bank u (w+1) k rest out
  have h1 : Runs (moveRun samples point) (bank u (w+1) k (t::rest) out)
      (v[point ↦ unary t]) (t+1) := by
    refine (moveRun_runs (A := samples) (B := point) (by decide)
      (s := bank u (w+1) k (t::rest) out) (a := t) (r := ulist rest) rfl).congr ?_ rfl
    rw [show bank u (w+1) k (t::rest) out point = List.nil from rfl,List.append_nil]
    funext A
    cases A <;> rfl
  have h2 := natWordFlow_runs alu (W := pw) (W' := base) (N := point) (N' := save)
    (One := one) (C := z) (T := tmp) (T' := aux) (by decide) w t (s := v[point ↦ unary t])
    rfl rfl rfl rfl rfl rfl (by clear_unit) rfl rfl
  let v3 := v[z ↦ enc (w+1) t][total ↦ enc (w+1) (num t)]
  have h4 := moveWord_runs (A := total) (B := tab) (T := tmp) (by decide)
    (enc (w+1) (num t)) (s := v3) rfl rfl
  have h5 := moveWord_runs (A := z) (B := tab) (T := tmp) (by decide)
    (enc (w+1) t) (s := v3[total ↦ List.nil][tab ↦ enc (w+1) (num t) ++ out]) rfl rfl
  refine (h1.seq (h2.seq (run.seq (h4.seq h5)))).congr ?_
    (by simp only [overhead,enc_length]; omega)
  unfold record
  rw [List.append_assoc]
  funext A
  cases A <;> rfl

theorem emit_runs (H : Kernel p u (w+1) k ts num B) {t : ℕ} (ht : t ∈ ts)
    (rest : List ℕ) (out : List Bool) :
    RunsLE (emit p) (bank u (w+1) k (t::rest) out)
      (bank u (w+1) k rest (record (w+1) num t ++ out)) (overhead w t + B) := by
  obtain ⟨ticks, bound, run⟩ := H t ht rest out
  exact (emit_exact (num := num) t rest out run).le (Nat.add_le_add_left bound _)

def sweep (p : Flow Reg) : Flow Reg := .loop (peekCode samples) (emit p)

theorem sweep_runs (H : Kernel p u (w+1) k ts num B) (G : ℕ) (out : List Bool)
    (hg : ∀ t ∈ ts, t ≤ G) :
    RunsLE (sweep p) (bank u (w+1) k ts out)
      (bank u (w+1) k List.nil ((ts.reverse.map (record (w+1) num)).flatten ++ out))
      (ts.length * (overhead w G + B + 1) + 1) := by
  induction ts generalizing out with
  | nil =>
    simp only [List.length_nil,zero_mul,zero_add,List.reverse_nil,List.map_nil,
      List.flatten_nil,List.nil_append]
    refine (Runs.exit ?_).le le_rfl
    refine Prod.ext rfl ?_
    funext A
    cases A <;> rfl
  | cons t ts ih =>
    have h := ih (fun a ha => H a (List.mem_cons_of_mem _ ha))
      (record (w+1) num t ++ out) (fun a ha => hg a (List.mem_cons_of_mem _ ha))
    have e := emit_runs H List.mem_cons_self ts out
    have le : overhead w t ≤ overhead w G := by
      have := hg t List.mem_cons_self
      unfold overhead
      gcongr
    refine (RunsLE.again (Census.peek_ulist_cons samples t ts (s := bank u (w+1) k (t::ts) out) rfl) e h).congr rfl ?_ ?_
    · simp [List.append_assoc]
    · rw [List.length_cons,Nat.succ_mul]
      omega

end HasseCounting.Stack.SampleSweep
