import MathProofs.PolyspacePoset.CounterMachine

/-! Embed the dispatcher up to its first selected result. Its
stationary weighted exit contributes no further dispatch moves.
An instruction enters the printer in reverse stack order. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume Division
namespace Weighted

variable {c : Hardware} {w t : ℕ}

theorem dispatch_entry {x y : Dispatch c.selector c.counter} {b : ℕ}
    (h : Flight (dispatcher c.selector c.counter) b t x y) (k : b+4 ≤ w) :
    Flight (system c) w t (.before x) (.before y) := by
  have sz (q : Dispatch c.selector c.counter) (a : dispatchSize q ≤ b) :
      storage (Stage.before (c := c) q) ≤ w := (Nat.add_le_add_right a _).trans k
  have g := h.lift (r := system c) (k := 1) Stage.before sz (by
    intro q e _ f
    cases q with
    | weighted => exact Flight.done (sz _ e)
    | _ => exact Flight.one (sz _ e) trivial rfl (sz _ f))
  rwa [Nat.mul_one] at g

theorem source_size {x y : Stage c} (g : Flight (system c) w t x y) : storage x ≤ w := by
  obtain ⟨_,_,_,s,_⟩ := g
  exact s 0 (Nat.zero_le _)

theorem copy_input (dim r u : Strip)
    (h : c.printer.states+dim.length+4*(r.length+u.length)+4 ≤ w) :
    Flight (system c) w (u.length+1) (.copy dim (u.map Mark.bit) r)
      (.run (engineStart c.printer dim (u.reverse++r))) := by
  induction u generalizing r with
  | nil =>
    refine Flight.one ?_ trivial rfl ?_ <;>
      simp only [system,storage,engine_start_size,List.map_nil,List.length_nil,
        List.reverse_nil,List.nil_append] at * <;> omega
  | cons b u ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,List.map_cons]
    rw [List.length_cons] at h
    have k := ih (b::r) (by rw [List.length_cons]; omega)
    have g : Flight (system c) w 1 (.copy dim (.bit b::u.map Mark.bit) r)
        (.copy dim (u.map Mark.bit) (b::r)) := by
      refine Flight.one ?_ trivial rfl ?_ <;>
        simp only [system,storage,List.length_cons,List.length_map] <;> omega
    exact (g.trans k).more (by omega)

end Weighted

end PolyspacePoset.Store.Physical.Builder
