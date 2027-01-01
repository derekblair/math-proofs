import MathProofs.DyadicRank.MomentLevelLocal
import MathProofs.DyadicRank.MomentShoreProgram

/-! The current level supplies every crossing test. The two
recursive calls share the remaining sheets. The leaf alone retains
the original input for possible self arcs of a general pattern. -/
noncomputable section
namespace DyadicRank.MomentLevel
open Finset Tape.Formula
open Route (Input)
open MomentShore (slates child tip)
variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable (N : Input n) (E : I → I → Prop)

def assemble : ℕ → List (Fin n) → (ℕ → Sheet n) → Finset I → (I → Fin n → Prop) →
    Tape.Formula (I × Fin n)
  | 0, vs, _, A, M => tip N E vs.toFinset A M
  | d+1, vs, P, A, M =>
    if A = ∅ then .lit 1 else
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    let D := (P 0).read
    let Q := fun j => P (j+1)
    gather A.powerset fun B =>
      gather (slates D s t B (A \ B)) fun u =>
        .node true (assemble d (left vs) Q B (child D E M t (A \ B) u))
          (assemble d (right vs) Q (A \ B) (child D E M s B u))

set_option maxHeartbeats 1000000 in
theorem assemble_eq (d : ℕ) (vs : List (Fin n)) (P : ℕ → Sheet n) (A : Finset I)
    (M M' : I → Fin n → Prop) (h : Covers N P d vs) (hn : vs.Nodup)
    (hm : EqualOn vs.toFinset M M') :
    assemble N E d vs P A M = MomentShore.build N E d vs A M' := by
  induction d generalizing vs P A M M' with
  | zero => exact EqualOn.tip_eq (N := N) hm E A
  | succ d ih =>
    obtain ⟨hl,hr⟩ := h.current hn
    obtain ⟨hx,hy⟩ := h.children hn
    obtain ⟨nl,nr,_⟩ := shores hn
    have h₁ : EqualOn (left vs).toFinset M M' := by
      intro i x hxi
      exact hm i x (by rw [← halves_union vs]; exact mem_union_left _ hxi)
    have h₂ : EqualOn (right vs).toFinset M M' := by
      intro i x hxi
      exact hm i x (by rw [← halves_union vs]; exact mem_union_right _ hxi)
    rw [assemble,MomentShore.build]
    by_cases ha : A = ∅
    · rw [ite_eq_left ha,ite_eq_left ha]
    rw [ite_eq_right ha,ite_eq_right ha]
    refine congrArg (gather A.powerset) (funext fun B => ?_)
    rw [hl.slate hr B (A \ B)]
    refine congrArg (gather _) (funext fun u => ?_)
    exact congrArg₂ (Tape.Formula.node true)
      (ih _ _ _ _ _ hx nl (h₁.child_eq hl E (A \ B) u))
      (ih _ _ _ _ _ hy nr (h₂.child_eq hr E B u))

def compile (o : Order (Fin n)) (p : ℕ) (P : ℕ → Sheet n) : MomentSingle.Expr n p :=
  if n = 0 then .lit 0 else
    assemble N (MomentShore.need p) (depth o) o.vertices P univ (fun _ _ => True)

theorem compile_eq (o : Order (Fin n)) (p : ℕ) {P : ℕ → Sheet n}
    (h : Covers N P (depth o) o.vertices) :
    compile N o p P = MomentShore.program o N p := by
  rw [compile,MomentShore.program]
  by_cases he : n = 0
  · rw [ite_eq_left he,ite_eq_left he]
  rw [ite_eq_right he,ite_eq_right he]
  exact assemble_eq N (MomentShore.need p) (depth o) o.vertices P univ
    (fun _ _ => True) (fun _ _ => True) h o.nodup (fun _ _ _ => Iff.rfl)

end DyadicRank.MomentLevel
