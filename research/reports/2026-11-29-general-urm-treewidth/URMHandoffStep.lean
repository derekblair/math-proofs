import URMHandoffFields

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
open Returns Linker
variable {w h n m : ℕ}

theorem return_eq (b : ℕ) (z : IndexTape.Store w h n m) (s : List Bool) (a : Bill)
    (saved : Saved) (free : List Bool) (code : Option (Bool × Bool × Head)) :
    report (onReturn b z s a saved free code) =
      Fused.onReturn b (display z) s a saved free code := by
  rcases code with _ | ⟨i,j,p⟩
  · rfl
  cases i <;> cases j
  · rfl
  · rw [onReturn,Fused.onReturn]
    apply fields_eq
    · exact single_eq w h n m z.bits
    · intros; rfl
  · simp only [onReturn,save_eq] <;> rfl
  · rw [onReturn,Fused.onReturn,recover_empty]
    apply fields_eq
    · exact pair_eq (OperandTape.restore w h n m saved.bits free [] 0).args z.bits
    · intros; rfl

def idle (v : MachineBits w h n m) : Reading w h n m := (((v,0),0),0)

def advance (b : ℕ) : MachineBits w h n m → Reading w h n m
  | (.down buf (false::false::s) l r y a,f) =>
    fields b buf s (a.pay 2 0 0 2) (Fused.seedSink (w := w) (h := h) (n := n) (m := m) id)
      fun rest bill out => (.up out rest l r y bill,f)
  | (.down buf (true::j::s) l r y a,f) =>
    let p := putPair j (!j) ⟨l,r⟩
    idle (.down buf s p.live p.free y (a.pay 2 0 4 2),f)
  | (.down _ _ _ _ _ _,f) => idle (.invalid,f)
  | (.up z s l r y a,f) => onReturn b z s a y f (getPair ⟨l,r⟩)
  | v => idle v

theorem advance_eq (b : ℕ) (v : MachineBits w h n m) :
    report (advance b v) = Fused.advance b (project v) := by
  obtain ⟨state,f⟩ := v
  cases state with
  | invalid => rfl
  | done => rfl
  | up z s l r y a => exact return_eq b z s a y f (getPair ⟨l,r⟩)
  | down buf s l r y a =>
    rcases s with _ | ⟨i,s⟩
    · rfl
    rcases s with _ | ⟨j,s⟩
    · cases i <;> rfl
    cases i <;> cases j
    · rw [advance,project,Fused.advance]
      apply fields_eq
      · rfl
      · intros; rfl
    · rfl
    · rfl
    · rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.return_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.advance_eq
