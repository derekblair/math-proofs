import URMForwardWalk

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse

/-- A specification for the sequence of decision positions visited
by a scan that advances one place per step. -/
def Ordered {m : ℕ} (start : ℕ) (es : List (Fin m)) : Prop :=
  match es with
  | [] => True
  | i::tail => i.val = start ∧ Ordered (start+1) tail

theorem ordered_succ {m : ℕ} (start : ℕ) (es : List (Fin m)) (h : Ordered start es) :
    Ordered (start+1) (es.map Fin.succ) := by
  induction es generalizing start with
  | nil => trivial
  | cons i es ih =>
    rw [Ordered] at h
    rw [List.map_cons,Ordered]
    exact ⟨congrArg Nat.succ h.1,ih (start+1) h.2⟩

theorem ordered_range (m : ℕ) : Ordered 0 (List.finRange m) := by
  induction m with
  | zero => simp [Ordered]
  | succ m ih =>
    rw [List.finRange_succ,Ordered]
    exact ⟨rfl,ordered_succ 0 _ ih⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.ordered_succ
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.ordered_range
