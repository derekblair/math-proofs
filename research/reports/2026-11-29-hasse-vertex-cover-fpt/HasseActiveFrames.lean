import HasseRootCount
import HasseShiftSweep

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines Grid CoMoMRecursiveEvaluator CoMoMActualStep
set_option maxRecDepth 4096
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def withActive (body : Flow Reg) : Flow Reg :=
  .seq (popWord pw tmp (work 0) (work 20) aux)
    (.seq body (popWord pw tmp (work 20) (work 0) aux))

def suspended {r : ℕ} (s : Store Reg) (W : ℕ) (p : Alphabet (r+1) → ℤ) :=
  s[work 0 ↦ Child.packed W r (fun i => p (.inl i))]
    [work 20 ↦ enc W (p (active (Alphabet r))) ++ s (work 20)]

structure ActiveReady {r : ℕ} (s : Store Reg) (W : ℕ) (p : Alphabet (r+1) → ℤ) : Prop where
  target : s (work 0) = Child.packed W (r+1) p
  width : s pw = unary W
  temp : s tmp = []
  scratch : s aux = []

theorem withActive_runs {r W c : ℕ} {s t : Store Reg} {body : Flow Reg}
    (p : Alphabet (r+1) → ℤ) (hs : ActiveReady s W p) (ht : ActiveReady t W p)
    (run : RunsLE body (suspended s W p) (suspended t W p) c) :
    RunsLE (withActive body) s t (c + 8*W + 6) := by
  have a := Child.suspend (I := pw) (J := tmp) (A := work 20) (T := aux)
    (by decide) W r p hs.target hs.width hs.temp hs.scratch
  have b := Child.resume (I := pw) (J := tmp) (A := work 20) (P := work 0) (T := aux)
    (by decide) W r p (t (work 20)) (s := suspended t W p) rfl rfl ht.width ht.temp ht.scratch
  refine ((a.le le_rfl).seq (run.seq (b.le le_rfl))).congr rfl ?_ (by omega)
  funext x
  by_cases h : x = work 0
  · subst x; exact ht.target.symm
  by_cases k : x = work 20
  · subst x; rfl
  simp [suspended,h,k]

theorem suspended_ready {M r W : ℕ} {s : Store Reg} (p : Alphabet (r+1) → ℤ)
    (h : SweepReady M r s) : SweepReady M r (suspended s W p) := by
  refine ⟨h.empty,h.bound,h.count,?_⟩
  intro i hi hl
  have ne (j : Fin 512) (hj : j.val < 12 ∨ 17 < j.val) : i ≠ j := by
    intro e; subst i; omega
  simp [suspended,ne 0 (by decide),ne 20 (by decide),h.scratch i hi hl]

/-- A positive child dimension still includes its own active coordinate. -/
def descend (body : Flow Reg) : Flow Reg :=
  .seq (drop (work 11)) (.seq body (put (work 11) true))

theorem descend_runs {r c : ℕ} {s t : Store Reg} {body : Flow Reg}
    (hs : s (work 11) = unary (r+1)) (ht : t (work 11) = unary (r+1))
    (run : RunsLE body (s[work 11 ↦ unary r]) (t[work 11 ↦ unary r]) c) :
    RunsLE (descend body) s t (c+2) := by
  have a := drop_runs (work 11) s
  rw [hs,unary_succ,List.tail_cons] at a
  have b := put_runs (work 11) true (t[work 11 ↦ unary r])
  rw [Function.update_self,Function.update_idem,← unary_succ,← ht,Function.update_eq_self] at b
  exact ((a.le le_rfl).seq (run.seq (b.le le_rfl))).mono (by omega)

end HasseCounting.Stack.SampleSweep
