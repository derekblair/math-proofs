import MathProofs.HasseJump.SlotSorting
import MathProofs.HasseJump.Indexed
import MathProofs.HasseJump.CertificateCost

/-! # Predicates scanned on numerical token lists

Checks carry a machine for a Boolean answer. They do not require the
cost model to encode propositions, functions or finite sets.
-/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open Extrema HasseTreedepth Param
open scoped Classical

abbrev Token := Pin Colour
variable {M : CostModel} {A B : Type} [Code A] [Code B]

def Check (M : CostModel) (p : A → Prop) :=
  ∃ f : A → Bool, PTS M f ∧ ∀ a, f a = true ↔ p a

namespace Check
variable {p q : A → Prop}

theorem run (h : Check M p) [DecidablePred p] : PTS M fun a => decide (p a) := by
  obtain ⟨_,hf,eq⟩ := h
  exact hf.of_eq fun a => Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (eq a).symm)

theorem branch (h : Check M p) [DecidablePred p] {f g : A → B} (u : PTS M f) (v : PTS M g) :
    PTS M fun a => if p a then f a else g a :=
  PTS.ite (c := p) h.run.1 u v

theorem pull (h : Check M p) {u : B → A} (t : PTS M u) : Check M fun b => p (u b) := by
  obtain ⟨_,hf,eq⟩ := h
  exact ⟨_,t.comp hf,fun _ => eq _⟩

theorem equiv (h : Check M p) (e : ∀ a, p a ↔ q a) : Check M q := by
  obtain ⟨_,hf,eq⟩ := h
  exact ⟨_,hf,fun a => (eq a).trans (e a)⟩

theorem both (h : Check M p) (k : Check M q) : Check M fun a => p a ∧ q a := by
  obtain ⟨_,u,e⟩ := h
  obtain ⟨_,v,d⟩ := k
  exact ⟨_,u.and' v,fun a => by rw [Bool.and_eq_true,e,d]⟩

theorem either (h : Check M p) (k : Check M q) : Check M fun a => p a ∨ q a := by
  obtain ⟨_,u,e⟩ := h
  obtain ⟨_,v,d⟩ := k
  exact ⟨_,u.or' v,fun a => by rw [Bool.or_eq_true,e,d]⟩

theorem neg (h : Check M p) : Check M fun a => ¬ p a := by
  obtain ⟨f,u,e⟩ := h
  refine ⟨_,u.not',fun a => ?_⟩
  change (!f a) = true ↔ ¬ p a
  rw [← e]
  cases f a <;> decide

theorem implies (h : Check M p) (k : Check M q) : Check M fun a => p a → q a :=
  (h.neg.either k).equiv fun _ => or_iff_not_imp_left.trans (by simp)

theorem iffTest (h : Check M p) (k : Check M q) : Check M fun a => p a ↔ q a :=
  ((h.implies k).both (k.implies h)).equiv fun _ => iff_def.symm

theorem natEq {f g : A → ℕ} (u : PTS M f) (v : PTS M g) : Check M fun a => f a = g a :=
  ⟨_,PTS.eq' u v,fun _ => decide_eq_true_iff⟩

theorem leq {f g : A → ℕ} (u : PTS M f) (v : PTS M g) : Check M fun a => f a ≤ g a :=
  ⟨_,PTS.le' u v,fun _ => decide_eq_true_iff⟩

theorem pinEq {f g : A → Token} (u : PTS M f) (v : PTS M g) : Check M fun a => f a = g a :=
  (natEq (u.comp pts_pinId) (v.comp pts_pinId)).equiv fun _ =>
    ⟨fun h => pinId_injective h,congrArg pinId⟩

theorem every {X : A → Pins} (s : PTS M fun a => tokens (X a)) {P : A → Token → Prop}
    (h : Check M fun z : A × Token => P z.1 z.2) :
    Check M fun a => ∀ i ∈ X a, P a i := by
  obtain ⟨f,u,e⟩ := h
  refine ⟨_,pts_allB (F := f) s u,fun a => ?_⟩
  simp only [List.all_eq_true,token_mem,e]

theorem mem {X : A → Pins} (s : PTS M fun a => tokens (X a)) {i : A → Token}
    (u : PTS M i) : Check M fun a => i a ∈ X a := by
  have ne : Check M fun a => ∀ j ∈ X a, i a ≠ j :=
    every s (P := fun a j => i a ≠ j) (pinEq (pts_up u) PTS.snd).neg
  exact ne.neg.equiv fun a => by simp [ne_eq]

end Check

theorem pts_lookup {X : A → Pins} {L : A → List ℕ} {i : A → Token}
    (s : PTS M fun a => tokens (X a)) (l : PTS M L) (u : PTS M i) :
    PTS M fun a => lookup (tokens (X a)) (L a) (i a) := by
  have ids := PTS.map₂ (F := fun _ => pinId) s (PTS.snd.comp pts_pinId)
  refine (PTS.getD' l (Certificate.pts_idx ids (u.comp pts_pinId)) 0).of_eq fun a => ?_
  let f : Token ↪ ℕ := ⟨pinId,pinId_injective⟩
  exact congrArg (fun j => (L a).getD j 0) (Frontier.Transport.idx f (tokens (X a)) (i a)).symm

end HasseJump.Clique.Slots.Syntax.Compiler
