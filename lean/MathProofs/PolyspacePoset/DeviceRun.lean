import MathProofs.PolyspacePoset.SourceDevice

/-! Link a device to the four-stack interpreter and the writer.
When generating, the suspended suffix and all data bits are
inaccessible to the device. The linked step has no dimension
parameter. -/
namespace PolyspacePoset.Store.Physical
open Machine Serial

inductive Linked (d : Device)
  | live (dim : Strip) (s : State)
  | busy (t : Script) (r : Strip) (z : Engine d)

variable {d : Device}

def linkedStep : Linked d → Linked d
  | .live dim s =>
    match requestOf s with
    | none => .live dim (stroke (fun _ => []) s)
    | some q =>
      match s with
      | .run h => .busy h.todo.tail h.data (engineStart d dim q)
      | .print .. => .live dim s
  | .busy t r z =>
    match command z with
    | none => .live z.dim (.print t r (beginWrite z.out))
    | some u => .busy t r (applyCmd z u)

def linkedBits : Linked d → ℕ
  | .live dim s => dim.length+stateBits s+1
  | .busy t r z => 4*(t.length+r.length)+engineBits z+9

def linked (d : Device) : System (Linked d) := ⟨linkedStep,linkedBits,fun _ => True⟩

variable {u w : ℕ} {z : Engine d} {t : Script} {r : Strip}

theorem finish_device (h : 4*(t.length+r.length)+engineBits z+u*(d.width+5)+9 ≤ w)
    (e : command (engineStep^[u] z) = none) :
    let y := engineStep^[u] z
    Flight (linked d) w (u+1) (.busy t r z)
      (.live y.dim (.print t r (beginWrite y.out))) := by
  induction u generalizing z with
  | zero =>
    change command z = none at e
    refine Flight.one ?_ trivial ?_ ?_
    · simp only [linked,linkedBits]; omega
    · simp only [linked,linkedStep,e,Function.iterate_zero_apply]
    · simp only [linked,linkedBits,stateBits,beginWrite,atPhase,writerSlots,
        Function.iterate_zero_apply,List.length_nil]
      unfold engineBits at h
      omega
  | succ u ih =>
    dsimp only
    rw [Function.iterate_succ_apply] at e ⊢
    have g := engine_growth z
    have a : 4*(t.length+r.length)+engineBits (engineStep z)+u*(d.width+5)+9 ≤ w := by
      rw [Nat.succ_mul u] at h
      omega
    cases c : command z with
    | none =>
      have fixed : engineStep z = z := by rw [engineStep,c]
      rw [fixed,Function.iterate_fixed fixed]
      refine (Flight.one (s := linked d) (y := .live z.dim (.print t r (beginWrite z.out)))
        ?_ trivial ?_ ?_).more (by omega)
      · simp only [linked,linkedBits]; omega
      · simp only [linked,linkedStep,c]
      · simp only [linked,linkedBits,stateBits,beginWrite,atPhase,writerSlots,List.length_nil]
        unfold engineBits at h
        omega
    | some cmd =>
      have b : Flight (linked d) w 1 (.busy t r z) (.busy t r (engineStep z)) := by
        refine Flight.one ?_ trivial ?_ ?_
        · simp only [linked,linkedBits]; omega
        · simp only [linked,linkedStep,engineStep,c]
        · simp only [linked,linkedBits]; omega
      exact (b.trans (ih a e)).more (by omega)

end PolyspacePoset.Store.Physical
