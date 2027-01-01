import URMAlignFilter
import URMForkStepSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload
open Stream.Returns (Head)
open Sequential.Serial (Copies)
open Sequential.Serial.Ribbon.Raw.Storage (portCopy portCopy_eq)
open Sequential.Serial.Ribbon.Spindle (cells copyHead copyHead_eq projectFork fork_project)
open Sequential.Serial.Ribbon.Spindle.ForkStep (execute execute_copy fork_max capacity after size)

/-- The index specifies the incoming source, including its stale side.
Each empty turn head retains the actual stale bits from its last use. -/
structure Source (h : Head) where
  word : Head
  left : List Bool
  right : List Bool
  restored : word = h
  left_fit : left.length ≤ h.live.length
  right_fit : right.length ≤ h.live.length

def seed (h : Head) : Source h := ⟨h,[],[],rfl,Nat.zero_le _,Nat.zero_le _⟩

variable {h : Head} (s : Source h)

/-- The made head goes to the grouped consumer. Keep the other
three heads in the loop. Neither reversal requires a fresh tape. -/
def refresh : Source h × Copies :=
  let v := Sequential.Serial.Ribbon.Spindle.ForkStep.execute .copy s.word [] s.left s.right
  have back : v.kept = h := by
    rw [show v = copyHead s.word [] s.left s.right from execute_copy _ _ _ _]
    exact (copyHead_eq s.word [] s.left s.right).1.trans s.restored
  have fit : v.left.free.length ≤ h.live.length ∧ v.right.free.length ≤ h.live.length := by
    obtain ⟨_,_,l,r⟩ := fork_max (fun _ x => x) s.word [] s.left s.right
    rw [show v = copyHead s.word [] s.left s.right from execute_copy _ _ _ _]
    change (copyHead s.word [] s.left s.right).left.free.length ≤ _ ∧
      (copyHead s.word [] s.left s.right).right.free.length ≤ _
    have a := s.left_fit
    have b := s.right_fit
    simp only [cells,s.restored] at l r
    simp only [copyHead,s.restored]
    constructor <;> omega
  (⟨v.kept,v.left.free,v.right.free,back,fit.1,fit.2⟩,projectFork v)

theorem refresh_eq : (refresh s).2 = portCopy h.live := by
  change projectFork (Sequential.Serial.Ribbon.Spindle.ForkStep.execute .copy s.word [] s.left s.right) = _
  rw [execute_copy,s.restored,portCopy_eq]
  exact fork_project (fun _ x => x) h [] s.left s.right

theorem vacant :
    let v := Sequential.Serial.Ribbon.Spindle.ForkStep.execute .copy s.word [] s.left s.right
    v.left.live = [] ∧ v.right.live = [] := by
  obtain ⟨_,_,a,b,_,_⟩ := Sequential.Serial.Ribbon.Spindle.forkHeads_spec
    (fun _ x => x) s.word [] s.left s.right
  simp only [execute_copy]
  exact ⟨a,b⟩

/-- Source, made head and both reversal heads at every elementary
pause, regardless of the number of previous visits. -/
theorem refresh_space (i : ℕ) :
    size (after .copy i (Sequential.Serial.Ribbon.Spindle.ForkStep.start s.word [] s.left s.right)) ≤ cells h+3*h.live.length := by
  refine ((Sequential.Serial.Ribbon.Spindle.ForkStep.room .copy s.word [] s.left s.right).1 i).trans ?_
  simp only [Sequential.Serial.Ribbon.Spindle.ForkStep.capacity,s.restored,List.length_nil,max_eq_right (Nat.zero_le _),
    max_eq_right s.left_fit,max_eq_right s.right_fit]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload.refresh_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload.vacant
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload.refresh_space
