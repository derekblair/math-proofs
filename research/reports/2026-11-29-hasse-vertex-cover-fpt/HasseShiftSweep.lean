import HasseTupleFrames

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines Odometer CoMoMRecursiveEvaluator CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def shiftSweep (body : Flow Reg) : Flow Reg :=
  bankSweep (.seq (offsetShift true)
    (.seq (.seq park (.seq body recallTuple)) (offsetShift false)))

/-- Keep the executable target as an ordinary function throughout.
The coefficient proofs can still use finitely supported targets. -/
def subtractOffset {r : ℕ} (p : Alphabet r → ℤ) (a : Alphabet r → ℕ) :=
  fun i => p i - (a i : ℤ)

theorem subtractOffset_eq {r : ℕ} (p : Alphabet r → ℤ) (a : Alphabet r → ℕ) :
    subtractOffset p a = ⇑(CoMoMActualLoop.inactiveTarget p a) := by
  funext i
  simp [subtractOffset]

def shifted {r : ℕ} (s : Store Reg) (w : ℕ) (p : Alphabet r → ℤ) (a : Alphabet r → ℕ) :=
  s[work 0 ↦ Child.packed (w+1) r (subtractOffset p a)]

def callTime (w M r c : ℕ) :=
  2*shiftCost w r M + (2*(M+r)+2 + (c + 2*(r*(2*M+4)+r+2)))

theorem shiftSweep_runs {M r c w : ℕ} {body : Flow Reg} (p : Alphabet r → ℤ)
    (v : ℕ → Store Reg)
    (ready : ∀ j ≤ (M+1)^r, SweepReady M r (v j))
    (clean : ∀ j ≤ (M+1)^r, offsetState (v j) (w+1) List.nil List.nil List.nil = v j)
    (target : ∀ j ≤ (M+1)^r, v j (work 0) = Child.packed (w+1) r p)
    (child : ∀ j < (M+1)^r, deg (roundOffset M r j) ≤ M →
      RunsLE body (parked (shifted (v j) w p (roundOffset M r j)) (tuple M r j))
        (parked (shifted (v (j+1)) w p (roundOffset M r j)) (tuple M r j)) c)
    (skip : ∀ j < (M+1)^r, ¬ deg (roundOffset M r j) ≤ M → v (j+1) = v j) :
    RunsLE (shiftSweep body) (v 0) (v ((M+1)^r)) (sweepTime M r (callTime w M r c)) := by
  refine bankSweep_runs v ready ?_ skip
  intro j hj hd
  let a := roundOffset M r j
  let xs := tuple M r j
  have ok (i) (hi : i ≤ (M+1)^r) : SweepReady M r (shifted (v i) w p a) := by
    have h := ready i hi
    refine ⟨h.empty,h.bound,h.count,?_⟩
    intro k hk hl
    have ne : k ≠ 0 := by intro he; subst k; exact (by decide : ¬ 12 ≤ (0 : Fin 512).val) hk
    simp [shifted,ne,h.scratch k hk hl]
  have inner := ((park_runs (ok j hj.le) xs).le le_rfl).seq
    ((child j hj hd).seq (recall_runs (ok (j+1) hj) xs (length_unrank _ _ _)))
  have eq (i) (hi : i ≤ (M+1)^r) :
      offsetState (visiting (v i) xs) (w+1) List.nil List.nil List.nil = visiting (v i) xs := by
    calc
      _ = visiting (offsetState (v i) (w+1) List.nil List.nil List.nil) xs := by
        funext x
        cases x with
        | work k =>
          by_cases h : k = 3
          · subst k; rfl
          simp [visiting,offsetState,h]
        | _ => rfl
      _ = _ := by rw [clean i hi]
  have moved (i) (hi : i ≤ (M+1)^r) :
      (offsetState (visiting (v i) xs) (w+1) List.nil List.nil List.nil)[work 0 ↦
        Child.packed (w+1) r (CoMoMActualLoop.inactiveTarget p a)] =
        visiting (shifted (v i) w p a) xs := by
    rw [eq i hi,← subtractOffset_eq]
    exact Function.update_comm (by decide : work 3 ≠ work 0) _ _ _
  have run := withOffset_runs (visiting (v j) xs) (visiting (v (j+1)) xs) w r p a
    (by unfold a; rw [roundDigits]; rfl) (by unfold a; rw [roundDigits]; rfl) (target j hj.le)
    (inner.congr (moved j hj.le).symm (moved (j+1) hj).symm le_rfl)
  rw [eq j hj.le,eq (j+1) hj] at run
  refine run.congr rfl ?_ ?_
  · rw [← target (j+1) hj]
    exact Function.update_eq_self (work 0) (visiting (v (j+1)) xs)
  · have hs : xs.sum ≤ M := by rw [roundDegree] at hd; exact hd
    have hl : xs.length = r := length_unrank _ _ _
    unfold callTime shiftCost
    rw [hl]
    change deg a ≤ M at hd
    gcongr

end HasseCounting.Stack.SampleSweep
