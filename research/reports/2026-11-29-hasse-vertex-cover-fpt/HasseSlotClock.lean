import HasseExactLoop
import HasseSlotTraversal

/-! Time the descending slot traversal in an initial bank. The multiplicity
list determines the cost of issuing a call and restoring the saved vector.
The child clock includes the deposit, so no separate bank write is charged. -/
namespace HasseCounting.Stack.SampleSweep.Clock
open Reg Arith Routines CoMoMRecursiveEvaluator CoMoMActualStep
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r w : ℕ} (s : Store Reg) (m : Fin M → ℕ) (hist old : List Bool)
  (D : Fin M → Alphabet r → ℚ) (p : Alphabet r → ℤ)

def dispatchTicks (cost : Fin M → ℕ) (i : ℕ) :=
  if hi : i < M then issueTicks m ⟨i,hi⟩ + cost ⟨i,hi⟩ + restoreTicks m else 0

/-- Push the delimiter, copy the bound, execute every tagged call and
finally consume the delimiter in one more dispatch test. -/
def slotTicks (cost : Fin M → ℕ) :=
  1 + (2*M+2) + (∑ i ∈ Finset.range M, dispatchTicks m cost i) + 1

variable {next : Bool → Flow Reg} {finish entry : Flow Reg} {t : Store Reg} {n : ℕ}

theorem slots_exact (emptyCase : M = 0 → entry = finish) (code : next true = afterCell finish)
    (cost : Fin M → ℕ)
    (child : ∀ k : Fin M,
      Child next true (calledSlot (collected s m D p w (k.val+1)) m hist old k)
        (stored (calledSlot (collected s m D p w (k.val+1)) m hist old k) true w
          (Exec.point r D (VertexCoverMoments.bump m k) p).num) (cost k))
    (done : Then next finish
      (slotState ((collected s m D p w 0)[work 21 ↦ old]) M (List.ofFn m) hist 0) t n) :
    Then next (startSlots entry)
      (slotState (s[work 21 ↦ old]) M (List.ofFn m) hist 0) t (slotTicks m cost + n) := by
  have loop : ∀ i ≤ M, ∀ f, (i = 0 → f = finish) → Then next (dispatchSlot f)
      (waitingSlot (collected s m D p w i) m hist old i) t
      ((∑ j ∈ Finset.range i, dispatchTicks m cost j) + n+1) := by
    intro i hi
    induction i with
    | zero =>
      intro f hf
      rw [hf rfl,Finset.range_zero,Finset.sum_empty]
      obtain ⟨u,a,b,eq,run,rest⟩ := done
      exact ⟨u,a+1,b,by omega,dispatchSlot_done_exact _ m hist old run,rest⟩
    | succ i ih =>
      intro f _
      let k : Fin M := ⟨i,hi⟩
      let v := collected s m D p w (i+1)
      obtain ⟨u,a,b,eq,run,rest⟩ := ih (by omega) finish (fun _ => rfl)
      rw [← collected_step s m D p k] at run
      have step := afterDeposit_exact v m hist old k w _ run
      rw [← code] at step
      have seg := child k t (restoreTicks m + a + b) ⟨u,_,b,rfl,step,rest⟩
      refine ⟨_,_,_,?_,dispatchSlot_more_exact v m hist old f k,seg⟩
      have price : dispatchTicks m cost i = issueTicks m k + cost k + restoreTicks m := by
        rw [dispatchTicks,dite_eq_left (show i < M from hi)]
      rw [Finset.sum_range_succ,price]
      omega
  obtain ⟨u,a,b,eq,run,rest⟩ := loop M le_rfl entry emptyCase
  have empty : collected s m D p w M = s := by
    have h : (slotValues m D p).length ≤ M := by simp [slotValues]
    simp only [collected,List.drop_eq_nil_of_le h]
    simp [cellWords]
  rw [empty] at run
  exact ⟨_,_,_,by unfold slotTicks; omega,startSlots_exact s m hist old run,rest⟩

end HasseCounting.Stack.SampleSweep.Clock
