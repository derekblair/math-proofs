import URMRelay

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

/-- A padded bit needs four actions, an actual bit five. Delivering
one bit costs two actions. Both phase changes have a failed pop. -/
theorem field (r : Head) (l a : Bool) (s : Spindle.State) (w : Head) (p : ℕ)
    (h : s.phase ≠ .done) :
    Trail (entry (.reading r l a s w)) p
      (entry (.reading r l a (Spindle.step s) w)) (p+Spindle.charge s) := by
  obtain ⟨pc,⟨t,g⟩,⟨u,f⟩,v,k,⟨d,e⟩,y⟩ := s
  cases pc with
  | done => exact False.elim (h rfl)
  | gather =>
    cases t with
    | nil => exact Trail.step (k := 1) rfl (Trail.stop _ _)
    | cons =>
      refine Trail.step (k := 3) rfl ?_
      refine Trail.step (k := 2) rfl ?_
      cases u with
      | nil =>
        refine Trail.step (k := 1) rfl ?_
        exact Trail.step (k := 2) rfl (Trail.stop _ _)
      | cons =>
        refine Trail.step (k := 3) rfl ?_
        refine Trail.step (k := 2) rfl ?_
        exact Trail.step (k := 2) rfl (Trail.stop _ _)
  | deliver =>
    cases d with
    | nil => exact Trail.step (k := 1) rfl (Trail.stop _ _)
    | cons =>
      refine Trail.step (k := 3) rfl ?_
      exact Trail.step (k := 2) rfl (Trail.stop _ _)

theorem expand {x y : Node} {k : ℕ} (go : move x = some (k,y)) (p : ℕ) :
    Trail (entry x) p (entry y) (p+k) := by
  cases x with
  | halt => cases go
  | next r l s w =>
    obtain ⟨xs,f⟩ := r
    cases xs <;> simp only [move,getBit] at go <;> cases go
    · exact Trail.step (k := 1) rfl (Trail.stop _ _)
    · refine Trail.step (k := 3) rfl ?_
      refine Trail.step (k := 1) rfl ?_
      refine Trail.step (k := 1) rfl ?_
      exact Trail.step (k := 1) rfl (Trail.stop _ _)
  | reading r l a s w =>
    by_cases h : s.phase = .done
    · obtain ⟨pc,t,u,v,d,e,⟨xs,f⟩⟩ := s
      change pc = .done at h
      subst pc
      cases xs with
      | nil =>
        simp only [move,if_true,getBit] at go
        cases go
        exact Trail.step (k := 1) rfl (Trail.stop _ _)
      | cons =>
        cases a <;> simp only [move,if_true,getBit,Bool.false_eq_true,if_false] at go <;>
          cases go
        · exact Trail.step (k := 3) rfl (Trail.stop _ _)
        · refine Trail.step (k := 3) rfl ?_
          exact Trail.step (k := 2) rfl (Trail.stop _ _)
    · simp only [move,h,if_false] at go
      cases go
      exact field r l a s w p h
  | rewind r l s w =>
    obtain ⟨pc,t,u,⟨xs,f⟩,d,e,z⟩ := s
    cases xs <;> simp only [move,getBit] at go <;> cases go
    · exact Trail.step (k := 1) rfl (Trail.stop _ _)
    · refine Trail.step (k := 3) rfl ?_
      exact Trail.step (k := 2) rfl (Trail.stop _ _)
  | output r l s w t =>
    obtain ⟨xs,f⟩ := w
    cases xs <;> simp only [move,getBit] at go <;> cases go
    · exact Trail.step (k := 1) rfl (Trail.stop _ _)
    · refine Trail.step (k := 3) rfl ?_
      exact Trail.step (k := 2) rfl (Trail.stop _ _)

theorem replay {x y : Node} {p q : ℕ} (tr : Path x p y q) :
    Trail (entry x) p (entry y) q := by
  induction tr with
  | stop => exact Trail.stop _ _
  | tick go _ ih => exact (expand go _).join ih

theorem select_path (xs f : List Bool) (v : Pack) :
    Trail (entry (beginPick xs f v)) v.work
      (entry (endPick xs f v)) (capture xs f v).data.work :=
  replay (capture_path xs f v)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.field
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.expand
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.replay
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.select_path
