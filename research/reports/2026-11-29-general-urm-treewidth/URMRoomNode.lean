import URMRoomRow

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

variable {L d j : ℕ} {s : Spindle.State} {b : Bool} {q : Head}

def Safe (L d j : ℕ) : Node → Prop
  | .next r l s w =>
    cells r ≤ j ∧ Field L d s ∧ Spindle.armed s ∧ cells w ≤ d ∧ (l = false → w.live = [])
  | .reading r l a s w => cells r ≤ j ∧ Reading L d l a s w
  | .rewind r _ s w => cells r ≤ j ∧ Field L d s ∧ cells w ≤ d
  | .output r _ s w y | .halt r _ s w y =>
    cells r ≤ j ∧ Field L d s ∧ cells w ≤ d ∧ cells y ≤ d ∧ w.live.length+y.live.length ≤ d

theorem rewind (cap : Field L d s) (e : getBit s.saved = some (b,q)) :
    Field L d {s with saved := q,source := putBit b s.source} := by
  obtain ⟨h,len⟩ := pop e
  obtain ⟨u,v,z,t,k,x,y⟩ := cap
  refine ⟨push b u (by omega),h.le.trans v,?_,t,k,x,y⟩
  simp only [putBit,List.length_cons]
  omega

theorem preserve {x y : Node} {p : ℕ} (go : move x = some (p,y)) (ok : Safe L d j x) :
    Safe L d j y := by
  cases x with
  | halt => cases go
  | next r l s w =>
    rw [Safe] at ok
    obtain ⟨rows,cap,ready,stack,free⟩ := ok
    cases e : getBit r with
    | none =>
      simp only [move,e] at go
      cases go
      exact ⟨rows,cap,stack⟩
    | some pair =>
      obtain ⟨b,q⟩ := pair
      simp only [move,e] at go
      cases go
      exact ⟨(pop e).1.le.trans rows,enter cap ready stack free b⟩
  | reading r l a s w =>
    rw [Safe] at ok
    obtain ⟨rows,h⟩ := ok
    by_cases done : s.phase = .done
    · cases e : getBit s.ordered with
      | none =>
        simp only [move,done,if_true,e] at go
        cases go
        obtain ⟨cap,ready⟩ := restart h.row done e
        exact ⟨rows,cap,ready,h.cap,h.unlocked⟩
      | some pair =>
        obtain ⟨b,q⟩ := pair
        cases a <;> simp only [move,done,if_true,e,Bool.false_eq_true,if_false] at go <;> cases go
        · exact ⟨rows,discard h e⟩
        · exact ⟨rows,keep h e⟩
    · simp only [move,done,if_false] at go
      cases go
      exact ⟨rows,h.step⟩
  | rewind r l s w =>
    rw [Safe] at ok
    obtain ⟨rows,cap,stack⟩ := ok
    cases e : getBit s.saved with
    | none =>
      simp only [move,e] at go
      cases go
      exact ⟨rows,cap,stack,Nat.zero_le _,(live w).trans stack⟩
    | some pair =>
      obtain ⟨b,q⟩ := pair
      simp only [move,e] at go
      cases go
      exact ⟨rows,rewind cap e,stack⟩
  | output r l s w dst =>
    rw [Safe] at ok
    obtain ⟨rows,cap,stack,out,len⟩ := ok
    cases e : getBit w with
    | none =>
      simp only [move,e] at go
      cases go
      exact ⟨rows,cap,stack,out,len⟩
    | some pair =>
      obtain ⟨b,q⟩ := pair
      simp only [move,e] at go
      cases go
      obtain ⟨eq,shorter⟩ := pop e
      refine ⟨rows,cap,eq.le.trans stack,push b out (by omega),?_⟩
      simp only [putBit,List.length_cons]
      omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.rewind
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.preserve
