import MathProofs.PolyspacePoset.CounterEntry

/-! Simulate each instruction with a polynomial bound independent
of the position in the trace. A halted printer has restored its
dimension, consumed its input and cleared its scratch stacks. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume Division
namespace Weighted

variable {c : Hardware} {w : ℕ}

theorem print_halt {z : Engine c.printer} (h : engineBits z+4 ≤ w) (e : command z = none) :
    Flight (system c) w 1 (.run z) (.between z.dim z.out) := by
  refine Flight.one h trivial ?_ ?_
  · simp only [system,move,e]
  · simp only [system,storage]
    unfold engineBits at h
    omega

theorem print_flight {z : Engine c.printer} {i : ℕ}
    (e : command (engineStep^[i] z) = none)
    (h : ∀ j ≤ i, engineBits (engineStep^[j] z)+4 ≤ w) :
    let y := engineStep^[i] z
    Flight (system c) w (i+1) (.run z) (.between y.dim y.out) := by
  induction i generalizing z with
  | zero => exact print_halt (h 0 le_rfl) e
  | succ i ih =>
    dsimp only
    rw [Function.iterate_succ_apply] at e ⊢
    have b : ∀ j ≤ i, engineBits (engineStep^[j] (engineStep z))+4 ≤ w := by
      intro j hj
      rw [← Function.iterate_succ_apply]
      exact h _ (Nat.succ_le_succ hj)
    cases p : command z with
    | none =>
      have f : engineStep z = z := by rw [engineStep,p]
      rw [f,Function.iterate_fixed f]
      exact (print_halt (h 0 (Nat.zero_le _)) p).more (by omega)
    | some cmd =>
      have g : Flight (system c) w 1 (.run z) (.run (engineStep z)) := by
        refine Flight.one (h 0 (Nat.zero_le _)) trivial ?_ (b 0 (Nat.zero_le _))
        simp only [system,move,p]
      exact (g.trans (ih e b)).more (by omega)

def Supports (c : Hardware) (t b : ℕ → ℕ) :=
  ∀ i : Rewrite, ∀ w, b i.n ≤ w →
    Flight (system c) w (t i.n) (.copy (dimension i.n) (i.src.map Mark.bit) [])
      (.between (dimension i.n) (i.dst.map Mark.bit))

theorem supports (d p : Device) (r : Prog) :
    ∃ (g : Device) (t b : ℕ → ℕ), Poly t ∧ Poly b ∧ Supports ⟨d,p,g,r⟩ t b := by
  obtain ⟨f⟩ := printer_exists
  let c : Hardware := ⟨d,p,f.machine,r⟩
  refine ⟨f.machine,_,_,(f.short.add f.elapsed).add (.const 2),
    ((((Poly.const f.machine.states).add .var).add ((Poly.const 4).mul f.short)).add
      f.live).add (.const 4),?_⟩
  intro i w h
  change f.machine.states+i.n+4*f.bound i.n+f.space i.n+4 ≤ w at h
  have b := f.limit i
  have start := copy_input (c := c) (w := w) (dimension i.n) [] i.src (by
    simp only [dimension,List.length_replicate,List.length_nil,c]; omega)
  rw [List.append_nil] at start
  obtain ⟨j,hj,u⟩ := f.run i
  dsimp only at u
  have stop := print_flight (c := c) (w := w) u.1 (by
    intro l hl
    exact (Nat.add_le_add_right (f.size i l (hl.trans hj)) _).trans (by omega))
  dsimp only at stop
  rw [u.2.1,u.2.2.2.2] at stop
  exact (start.trans stop).more (show _ ≤ f.bound i.n+f.time i.n+2 by omega)

end Weighted

end PolyspacePoset.Store.Physical.Builder
