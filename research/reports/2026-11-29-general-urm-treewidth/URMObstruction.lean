import URMInduced

namespace URMForestLift.Reduction
variable {I V W : Type} [LinearOrder W]
    {p : I → V × V} {w : I → W} {a s : I → Prop}

/-- The obstruction uses *all* input edges at least as strong as i,
including other edges tied with i. It characterizes survival of whole
score classes, even though it need not characterize a single tie choice. -/
def Bypass (p : I → V × V) (w : I → W) (a : I → Prop) (i : I) :=
  Path p (fun e => a e ∧ w i ≤ w e ∧ e ≠ i) (p i).1 (p i).2

theorem On.survive_iff (g : On p w a s) (sel : W → Prop) :
    (∀ i, a i → sel (w i) → s i) ↔ (∀ i, a i → sel (w i) → ¬ Bypass p w a i) := by
  constructor
  · intro safe i hi chosen path
    apply g.forest i (safe i hi chosen)
    apply transport id _ path
    intro j hj
    rcases hj.2.1.eq_or_lt with eq|lt
    · exact direct j ⟨safe j hj.1 (eq ▸ chosen),hj.2.2⟩
    · apply transport id _ (g.span j hj.1)
      intro k hk
      refine direct k ⟨hk.1,?_⟩
      intro e
      exact lt.ne (le_antisymm lt.le (by simpa only [e] using hk.2))
  · intro clear i hi chosen
    by_contra lost
    apply clear i hi chosen
    exact transport id (fun j hj => direct j
      ⟨g.sub j hj.1,hj.2,fun e => lost (e ▸ hj.1)⟩) (g.span i hi)

end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.On.survive_iff
