import HasseOffsetTraversal
import HasseShiftSweep

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines Odometer CoMoMRecursiveEvaluator CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def openBlock (body : Flow Reg) := Flow.seq (offsetShift true) (.seq park body)
def closeBlock (body finish : Flow Reg) := Flow.seq recallTuple
  (.seq (offsetShift false) (resumeOffset (openBlock body) finish))

def traversalCost (M r c n : ℕ) :=
  (2*r+2+(r*(2*M+4)+1)) + ((M+1)^r*offsetCharge M r c + (r*M+r+1+n))

/-- Shift and restore at the actual degree. A child changes the bank
from v j to v (j+1), so these are two different stores. -/
theorem shiftPair {M r w : ℕ} (p : Alphabet r → ℤ)
    (v : ℕ → Store Reg)
    (ready : ∀ j ≤ (M+1)^r, SweepReady M r (v j))
    (clean : ∀ j ≤ (M+1)^r, offsetState (v j) (w+1) List.nil List.nil List.nil = v j)
    (target : ∀ j ≤ (M+1)^r, v j (work 0) = Child.packed (w+1) r p)
    (j : ℕ) (hj : j < (M+1)^r) :
    let a := roundOffset M r j
    let xs := tuple M r j
    SweepReady M r (shifted (v j) w p a) ∧
    SweepReady M r (shifted (v (j+1)) w p a) ∧
    Runs (offsetShift true) (visiting (v j) xs)
      (visiting (shifted (v j) w p a) xs) (shiftCost w r (deg a)) ∧
    Runs (offsetShift false) (visiting (shifted (v (j+1)) w p a) xs)
      (visiting (v (j+1)) xs) (shiftCost w r (deg a)) := by
  intro a xs
  have ok (i) (hi : i ≤ (M+1)^r) : SweepReady M r (shifted (v i) w p a) := by
    have h := ready i hi
    refine ⟨h.empty,h.bound,h.count,?_⟩
    intro k hk hl
    have ne : k ≠ 0 := by intro he; subst k; exact (by decide : ¬ 12 ≤ (0 : Fin 512).val) hk
    simp [shifted,ne,h.scratch k hk hl]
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
  let u := visiting (v (j+1)) xs
  have hu : u (work 3) = ulist (digitsOf a) := by unfold a; rw [roundDigits]; rfl
  let z := visiting (v j) xs
  have h : z (work 3) = ulist (digitsOf a) := by unfold a; rw [roundDigits]; rfl
  let q := (CoMoMActualLoop.inactiveTarget p a : Alphabet r → ℤ)
  have d := offsetShift_runs z w r p a true h (target j hj.le)
  have eqShift : (fun i => p i + if true then -(a i : ℤ) else (a i : ℤ)) = q := by
    funext i; simp [q,sub_eq_add_neg]
  rw [eqShift] at d
  let back := u[work 0 ↦ Child.packed (w+1) r q]
  have b := offsetShift_runs back w r q a false hu (by simp [back])
  have ep : (fun i => q i + if false then -(a i : ℤ) else (a i : ℤ)) = p := by
    funext i; simp [q]
  have et : offsetState back (w+1) List.nil List.nil List.nil =
      (offsetState u (w+1) List.nil List.nil List.nil)[work 0 ↦ Child.packed (w+1) r q] := by
    funext x
    cases x with
    | work i =>
      by_cases hi : i = 0
      · subst i; rfl
      simp [offsetState,back,hi]
    | _ => rfl
  simp only [ep,et,Function.update_idem] at b
  dsimp only [z,q] at d
  dsimp only [u,q] at b
  rw [moved j hj.le,eq j hj.le] at d
  rw [moved (j+1) hj,eq (j+1) hj] at b
  have restore : u[work 0 ↦ Child.packed (w+1) r p] = u := by
    rw [← target (j+1) hj]
    exact Function.update_eq_self (work 0) u
  rw [restore] at b
  exact ⟨ok j hj.le,ok (j+1) hj,d,b⟩

theorem traverseShifted {next : Bool → Flow Reg} {finish : Flow Reg} {t : Store Reg} {n : ℕ}
    {M r c w : ℕ} {body : Flow Reg} (p : Alphabet r → ℤ)
    (v : ℕ → Store Reg)
    (ready : ∀ j ≤ (M+1)^r, SweepReady M r (v j))
    (clean : ∀ j ≤ (M+1)^r, offsetState (v j) (w+1) List.nil List.nil List.nil = v j)
    (target : ∀ j ≤ (M+1)^r, v j (work 0) = Child.packed (w+1) r p)
    (child : ∀ j < (M+1)^r, deg (roundOffset M r j) ≤ M → ∀ b,
      ThenLoop next (closeBlock body finish)
        (parked (shifted (v (j+1)) w p (roundOffset M r j)) (tuple M r j)) t b →
      ThenLoop next body
        (parked (shifted (v j) w p (roundOffset M r j)) (tuple M r j)) t (c+b))
    (skip : ∀ j < (M+1)^r, ¬ deg (roundOffset M r j) ≤ M → v (j+1) = v j)
    (done : ThenLoop next finish (v ((M+1)^r)) t n) :
    ThenLoop next (startOffsets (openBlock body)) (v 0) t
      (traversalCost M r (callTime w M r c) n) := by
  refine traverseOffsets v ready skip ?_ done
  intro j hj hd budget rest
  let a := roundOffset M r j
  let xs := tuple M r j
  obtain ⟨start,stop,d,b⟩ := shiftPair p v ready clean target j hj
  have after := ThenLoop.prepend (recall_runs stop xs (length_unrank _ _ _))
    (ThenLoop.prepend (b.le le_rfl) rest)
  have before := ThenLoop.prepend (d.le le_rfl)
    (ThenLoop.prepend ((park_runs start xs).le le_rfl) (child j hj hd _ after))
  apply before.weaken
  have hs : xs.sum ≤ M := by rw [roundDegree] at hd; exact hd
  have hl : xs.length = r := length_unrank _ _ _
  have sc : shiftCost w r (deg a) ≤ shiftCost w r M := by
    change deg a ≤ M at hd
    unfold shiftCost
    gcongr
  have rc : r*(2*xs.sum+4) ≤ r*(2*M+4) := by gcongr
  unfold callTime
  unfold a at sc
  omega

end HasseCounting.Stack.SampleSweep
