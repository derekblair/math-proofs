import MathProofs.DyadicRank.StoredChoiceReplay

/-! Specialize the additive accounting to one tick per transition.
This gives an explicit recursion bound for the output stream. The
machine can stop on the empty return without maintaining that bound. -/
noncomputable section
namespace DyadicRank.StoredChoice
open StoredJet (Program)
open StoredPulse (Event)
variable {n p : ℕ} {G : List ℕ → Program n p}
  {s t : Phase} {es : List (Event n p)} {c : ℕ}

def clock : Rates := ⟨1,0,0⟩

theorem tick_one (h : tick G clock s = some (t,es,c)) : c = 1 := by
  cases s with
  | enter j xs =>
    cases j <;> simp only [tick,Option.some.injEq,Prod.mk.injEq] at h <;> exact h.2.2.symm
  | back j xs =>
    cases xs with
    | nil => cases h
    | cons d xs =>
      simp only [tick,Option.some.injEq,Prod.mk.injEq] at h
      exact h.2.2.symm
  | resume j d xs =>
    cases d <;> simp only [tick,Option.some.injEq,Prod.mk.injEq] at h <;> exact h.2.2.symm

def drive (G : List ℕ → Program n p) : ℕ → Phase → List (Event n p)
  | 0, _ => []
  | m+1, s =>
    match tick G clock s with
    | none => []
    | some (t,out,_) => out ++ drive G m t

theorem Runs.drive_eq (h : Runs G clock s t es c) (m : ℕ) :
    drive G (c+m) s = es ++ drive G m t := by
  induction h generalizing m with
  | one _ ht => rw [tick_one ht,Nat.add_comm 1,drive,ht]
  | join _ _ ha hb =>
    rw [Nat.add_assoc,ha,hb,List.append_assoc]

def stream (a : Fin n) (P : Program (n+n) p) :=
  drive (invoke a P) (3*edges p+1) (.enter p [])

theorem stream_spec (a : Fin n) (P : Program (n+n) p) :
    Runs (invoke a P) clock (.enter p []) (.back p []) (stream a P) (3*edges p+1) ∧
      Emits (stream a P) (StoredPad.reduce a P) := by
  obtain ⟨out,h,he⟩ := reduce a P clock
  have hc : bill clock p = 3*edges p+1 := by simp [bill_eq,clock]
  rw [hc] at h
  have hu : stream a P = out := by
    simpa only [stream,Nat.add_zero,drive,List.append_nil] using h.drive_eq 0
  rw [hu]
  exact ⟨h,he⟩

end DyadicRank.StoredChoice
