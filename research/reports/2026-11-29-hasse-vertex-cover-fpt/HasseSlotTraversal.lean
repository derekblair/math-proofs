import HasseSlotReturn
import HasseCellIndex

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines CoMoMRecursiveEvaluator CoMoMActualStep
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r w B : ℕ} (s : Store Reg) (m : Fin M → ℕ) (hist old : List Bool)
  (D : Fin M → Alphabet r → ℚ) (p : Alphabet r → ℤ)

def slotValues := List.ofFn fun k : Fin M => (Exec.point r D (VertexCoverMoments.bump m k) p).num

/-- The unvisited slots are 0 through i-1. The completed suffix sits above
all earlier blocks, including the enclosing frames. -/
def collected (w i : ℕ) :=
  s[work 25 ↦ cellWords (w+1) ((slotValues m D p).drop i) ++ s (work 25)]

theorem collected_step (k : Fin M) :
    stored (collected s m D p w (k.val+1)) true w
        (Exec.point r D (VertexCoverMoments.bump m k) p).num =
      collected s m D p w k.val := by
  have h : k.val < (slotValues m D p).length := by simp [slotValues]
  unfold stored collected
  rw [List.drop_eq_getElem_cons h]
  simp [recordStack,slotValues,cellWords]

def slotCharge (M S w B r : ℕ) :=
  issueCost M S M + descentCost w B r + 4*w+8 + (S+1+M+1 + 2*(M*(2*S+3+1)+M+2))

def ThenLoop (next : Bool → Flow Reg) (f : Flow Reg) (v t : Store Reg) (cost : ℕ) : Prop :=
  ∃ u a b, a+b ≤ cost ∧ RunsLE f v u a ∧ Segment (handlers next) u t b

variable {next : Bool → Flow Reg} {finish : Flow Reg} {t : Store Reg} {n : ℕ}

theorem traverseSlotsFrom {entry : Flow Reg} (emptyCase : M = 0 → entry = finish) (code : next true = afterCell finish) (ready : CallReady s w p)
    (range : ∀ i, -2^w ≤ p i ∧ p i < 2^w)
    (child : ∀ k : Fin M, ResumeTrace (handlers next) w B (VertexCoverMoments.bump m k) r D p
      (marked (tagged (calledSlot (collected s m D p w (k.val+1)) m hist old k) true)))
    (done : ThenLoop next finish
      (slotState ((collected s m D p w 0)[work 21 ↦ old]) M (List.ofFn m) hist 0) t n) :
    ThenLoop next (startSlots entry)
      (slotState (s[work 21 ↦ old]) M (List.ofFn m) hist 0) t
      (1+(2*M+2+(M*slotCharge M (List.ofFn m).sum w B r + n+1))) := by
  let S := (List.ofFn m).sum
  let C := slotCharge M S w B r
  have loop : ∀ i ≤ M, ∀ f, (i = 0 → f = finish) → ThenLoop next (dispatchSlot f)
      (waitingSlot (collected s m D p w i) m hist old i) t (i*C+n+1) := by
    intro i hi
    induction i with
    | zero =>
      intro f hf
      rw [hf rfl]
      obtain ⟨u,a,b,le,run,rest⟩ := done
      exact ⟨u,a+1,b,by omega,dispatchSlot_done _ m hist old run,rest⟩
    | succ i ih =>
      intro f _
      let k : Fin M := ⟨i,hi⟩
      let v := collected s m D p w (i+1)
      obtain ⟨u,a,b,le,run,rest⟩ := ih (by omega) finish (fun _ => rfl)
      rw [← collected_step s m D p k] at run
      have h : CallReady (calledSlot v m hist old k) w p :=
        ⟨ready.target,ready.count,ready.width,ready.temp,ready.scratch,ready.left,
         ready.out,ready.saved,ready.result⟩
      have seg := slotSegment v m hist old code k h range (child k) run rest
      refine ⟨_,_,_,?_,dispatchSlot_more v m hist old f k,seg⟩
      have bound : issueCost M S k.val ≤ issueCost M S M := by
        unfold issueCost
        have hk : k.val ≤ M := k.isLt.le
        gcongr
      rw [Nat.succ_mul i C]
      unfold C slotCharge at le ⊢
      dsimp [S] at *
      omega
  obtain ⟨u,a,b,le,run,rest⟩ := loop M le_rfl entry emptyCase
  have empty : collected s m D p w M = s := by
    have h : (slotValues m D p).length ≤ M := by simp [slotValues]
    simp only [collected,List.drop_eq_nil_of_le h]
    simp [cellWords]
  rw [empty] at run
  exact ⟨_,_,_,by dsimp [C,S] at le; omega,startSlots_runs s m hist old run,rest⟩

theorem traverseSlots (code : next true = afterCell finish) (ready : CallReady s w p)
    (range : ∀ i, -2^w ≤ p i ∧ p i < 2^w)
    (child : ∀ k : Fin M, ResumeTrace (handlers next) w B (VertexCoverMoments.bump m k) r D p
      (marked (tagged (calledSlot (collected s m D p w (k.val+1)) m hist old k) true)))
    (done : ThenLoop next finish
      (slotState ((collected s m D p w 0)[work 21 ↦ old]) M (List.ofFn m) hist 0) t n) :
    ThenLoop next (startSlots finish)
      (slotState (s[work 21 ↦ old]) M (List.ofFn m) hist 0) t
      (1+(2*M+2+(M*slotCharge M (List.ofFn m).sum w B r + n+1))) :=
  traverseSlotsFrom s m hist old D p (fun _ => rfl) code ready range child done

end HasseCounting.Stack.SampleSweep
