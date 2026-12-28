import URMHandoffShape
import URMHandoffLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
open Linker Returns
variable {w h n m : ℕ}

def Intact : MachineBits w h n m → Prop
  | (.up z _ _ _ _ _,_) => Form z
  | (.done z _ _ _ _ _,_) => Form z
  | _ => True

theorem fields_intact {α : Type} {f : Marks.Field α} {d : Marks.Head.Device f}
    (b : ℕ) (buf : Buffer w h n m) (s : List Bool) (a : Bill) (k : Fused.Sink d Fused.Loaded)
    (next : List Bool → Bill → IndexTape.Store w h n m → MachineBits w h n m)
    (ok : ∀ t c z, Form z → Intact (next t c z)) :
    Intact (fields b buf s a k next).1.1.1 := by
  simp only [fields,through]
  apply ok
  exact close_form _ _

theorem return_intact (b : ℕ) (z : IndexTape.Store w h n m) (s : List Bool) (a : Bill)
    (saved : Saved) (free : List Bool) (code : Option (Bool × Bool × Head)) (ok : Form z) :
    Intact (onReturn b z s a saved free code).1.1.1 := by
  rcases code with _ | ⟨i,j,p⟩
  · exact True.intro
  cases i <;> cases j
  · exact ok
  · rw [onReturn]
    apply fields_intact
    exact fun _ _ _ form => form
  · exact True.intro
  · rw [onReturn]
    apply fields_intact
    exact fun _ _ _ form => form

theorem advance_intact (b : ℕ) (v : MachineBits w h n m) (ok : Intact v) :
    Intact (advance b v).1.1.1 := by
  obtain ⟨state,f⟩ := v
  cases state with
  | invalid => exact ok
  | done => exact ok
  | up z s l r y a => exact return_intact b z s a y f (getPair ⟨l,r⟩) ok
  | down buf s l r y a =>
    rcases s with _ | ⟨i,s⟩
    · exact True.intro
    rcases s with _ | ⟨j,s⟩
    · cases i <;> exact True.intro
    cases i <;> cases j
    · rw [advance]
      apply fields_intact
      exact fun _ _ _ form => form
    · exact True.intro
    · exact True.intro
    · exact True.intro

theorem sample_intact (b i : ℕ) (v : MachineBits w h n m) (ok : Intact v) :
    Intact (sample b i v).1.1.1 := by
  induction i generalizing v with
  | zero => exact ok
  | succ i ih => exact ih _ (advance_intact b v ok)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.fields_intact
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.return_intact
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.advance_intact
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.sample_intact
