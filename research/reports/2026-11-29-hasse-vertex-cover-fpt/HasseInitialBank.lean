import HasseResumeShift
import HasseRankedCells

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines Odometer CoMoMRecursiveEvaluator CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

/-- Records are prepended, in reverse order of accepted rounds. -/
def bankOrder (M r : ℕ) : ℕ → List (Alphabet r → ℕ)
  | 0 => []
  | i+1 => if deg (roundOffset M r i) ≤ M then roundOffset M r i :: bankOrder M r i
    else bankOrder M r i

variable {M r : ℕ} (s : Store Reg) (m : Fin M → ℕ) (D : Fin M → Alphabet r → ℚ)
  (p : Alphabet r → ℤ) (w : ℕ)

noncomputable def initialCell (a : Alphabet r → ℕ) (k : Fin M) :=
  (Exec.point r D (VertexCoverMoments.bump m k) (CoMoMActualLoop.inactiveTarget p a)).num

noncomputable def filled (j : ℕ) :=
  s[work 25 ↦ cellWords (w+1) (bankValues (initialCell m D p) (bankOrder M r j)) ++ s (work 25)]

noncomputable def blockFrame (j : ℕ) :=
  parked (shifted (filled s m D p w j) w p (roundOffset M r j)) (tuple M r j)

theorem filled_step (j : ℕ) (ok : deg (roundOffset M r j) ≤ M) :
    parked (shifted (filled s m D p w (j+1)) w p (roundOffset M r j)) (tuple M r j) =
      collected (blockFrame s m D p w j) m D (CoMoMActualLoop.inactiveTarget p (roundOffset M r j)) w 0 := by
  funext x
  by_cases hx : x = work 25
  · subst x
    simp [blockFrame,parked,shifted,filled,collected,bankOrder,ok,bankValues,cellWords,
      slotValues]
    rfl
  · simp [blockFrame,parked,shifted,filled,collected,Function.update_apply,hx]

def beginBank := startOffsets (openBlock (startSlots .nop))
def resumeBank (finish : Flow Reg) := afterCell (closeBlock (startSlots .nop) finish)

def blockTime (M S w B r : ℕ) := 1+(2*M+2+(M*slotCharge M S w B r+1))

variable {next : Bool → Flow Reg} {finish : Flow Reg} {t : Store Reg} {n B : ℕ}

theorem buildBank (pos : 0 < M) (code : next true = resumeBank finish)
    (hist old : List Bool)
    (ready : ∀ j ≤ (M+1)^r, SweepReady M r (filled s m D p w j))
    (clean : ∀ j ≤ (M+1)^r, offsetState (filled s m D p w j) (w+1) List.nil List.nil List.nil = filled s m D p w j)
    (target : s (work 0) = Child.packed (w+1) r p)
    (frame : ∀ j < (M+1)^r, deg (roundOffset M r j) ≤ M →
      let v := blockFrame s m D p w j
      let q := (CoMoMActualLoop.inactiveTarget p (roundOffset M r j) : Alphabet r → ℤ)
      slotState (v[work 21 ↦ old]) M (List.ofFn m) hist 0 = v ∧
      CallReady v w q ∧ (∀ i, -2^w ≤ q i ∧ q i < 2^w) ∧
      ∀ k : Fin M, ResumeTrace (handlers next) w B (VertexCoverMoments.bump m k) r D q
        (marked (tagged (calledSlot (collected v m D q w (k.val+1)) m hist old k) true)))
    (done : ThenLoop next finish (filled s m D p w ((M+1)^r)) t n) :
    ThenLoop next beginBank s t
      (traversalCost M r (callTime w M r (blockTime M (List.ofFn m).sum w B r)) n) := by
  have first : filled s m D p w 0 = s := by simp [filled,bankOrder,bankValues,cellWords]
  rw [← first]
  refine traverseShifted p (filled s m D p w) ready clean (by intros; exact target) ?_ ?_ done
  · intro j hj ok b rest
    obtain ⟨eq,h,range,child⟩ := frame j hj ok
    rw [filled_step s m D p w j ok] at rest
    let v := blockFrame s m D p w j
    let q := (CoMoMActualLoop.inactiveTarget p (roundOffset M r j) : Alphabet r → ℤ)
    let u := collected v m D q w 0
    have same : slotState (u[work 21 ↦ old]) M (List.ofFn m) hist 0 = u := by
      funext x
      by_cases hx : x = work 25
      · subst x; rfl
      · have e := congrFun eq x
        change slotState (v[work 21 ↦ old]) M (List.ofFn m) hist 0 x = v x at e
        simpa only [u,collected,slotState,Function.update_apply,hx,ite_false] using e
    change ThenLoop next (closeBlock (startSlots .nop) finish) u t b at rest
    have fin : ThenLoop next (closeBlock (startSlots .nop) finish)
        (slotState (u[work 21 ↦ old]) M (List.ofFn m) hist 0) t b := by rwa [same]
    have a := traverseSlotsFrom v m hist old D q (entry := .nop) (by omega) code h range child fin
    rw [eq] at a
    exact a.weaken (by unfold blockTime; omega)
  · intro j _ bad
    simp [filled,bankOrder,bad]

end HasseCounting.Stack.SampleSweep
