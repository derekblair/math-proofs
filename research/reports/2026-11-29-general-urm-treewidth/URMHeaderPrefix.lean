import URMHeaderRoute

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open Returns (Head putBit)

/-- The individual halver phases have no choice of successor. -/
theorem unique_half {s t v : Source.Half.State} (h : Source.Half.Move s t)
    (k : Source.Half.Move s v) : t = v := by
  cases h <;> cases k <;> rfl

theorem Step.unique {s t v : Point} (h : Step s t) (k : Step s v) : t = v := by
  cases h with
  | load => cases k; rfl
  | half b a h =>
    cases k with
    | half _ _ e => rw [unique_half h e]
    | emit => cases h
  | emit =>
    cases k with
    | half _ _ e => cases e
    | emit => rfl
  | again b x y a p go =>
    cases k with
    | again => rfl
    | stop => simp [more] at go
  | stop =>
    cases k with
    | again _ _ _ _ _ go => simp [more] at go
    | stop => rfl

/-- No continuation is assumed for the observed prefix.
Determinism forces it to lie on the completed path. -/
theorem Path.remainder {x y : Point} {v : File} (h : Path x y)
    (full : Path x (.done v)) : Path y (.done v) := by
  induction h with
  | idle => exact full
  | next e _ ih =>
    cases full with
    | idle => cases e
    | next k tail =>
      rw [← e.unique k] at tail
      exact ih tail

theorem prefix_le (n : ℕ) (s : List Bool) (x y a : Head) (p : ℕ)
    (hdr : x.live = KeyBits.tag n s) {u : Point}
    (h : Path (.load false ⟨x,y,a,p⟩) u) :
    u.file.paid ≤ p+bill n ∧ size u.file ≤ size (roll x y a p) := by
  have tr : Path (.load false ⟨x,y,a,p⟩) (.done (roll x y a p)) :=
    roll_path n s x y a p false hdr
  have bound := (h.remainder tr).growth
  have paid := (roll_eq n s x y a p hdr).2.2.2.1
  exact ⟨bound.1.trans paid.le,bound.2⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.unique_half
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.Step.unique
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.Path.remainder
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.prefix_le
