import MathProofs.HasseJump.ExpressionProbeSpan

/-! # Search layers for independent representatives

A free vertex is a source when neither of its tags has been selected.
An arc to a representative means that removing that representative
loses the ability to span one of the current vertex's vectors. We
test for an augmentation before advancing to the next layer.
-/

namespace HasseJump.Clique.Search.Probe
open Finset

variable {V : Type} [DecidableEq V] (G : V → V → Prop) [DecidableRel G]

structure Matching (W U : Finset V) (B : Finset (V × Bool)) : Prop where
  inside : ∀ p ∈ B, p.1 ∈ U
  unique : ∀ p ∈ B, ∀ q ∈ B, p.1 ∉ W → p.1 = q.1 → p = q
  ind : FreeFamily G B
  fixed : ∀ p ∈ owners W, Spanned G (B ∩ owners W) p

def Missing (B : Finset (V × Bool)) (x : V) := ∀ q ∈ B, q.1 ≠ x

noncomputable def layer (W U : Finset V) (B : Finset (V × Bool)) :
    ℕ → Finset V
  | 0 => by
    classical
    exact (U \ W).filter (Missing B)
  | j+1 => by
    classical
    let S := layer W U B j
    exact S ∪ (U \ W).filter fun x =>
      ∃ p ∈ owners S, ∃ q ∈ B, q.1 = x ∧ ¬ Spanned G (B.erase q) p

def Blocked (S : Finset V) (B : Finset (V × Bool)) :=
  ∀ p ∈ owners S, Spanned G B p

variable {G} {W U : Finset V} {B : Finset (V × Bool)} {j : ℕ} {x : V}

theorem source_iff :
    x ∈ layer G W U B 0 ↔ x ∈ U \ W ∧ Missing B x := by
  classical
  rw [layer,mem_filter]

theorem step_iff :
    x ∈ layer G W U B (j+1) ↔ x ∈ layer G W U B j ∨
      x ∈ U \ W ∧ ∃ p ∈ owners (layer G W U B j),
        ∃ q ∈ B, q.1 = x ∧ ¬ Spanned G (B.erase q) p := by
  classical
  rw [layer,mem_union,mem_filter]

theorem layer_mono : layer G W U B j ⊆ layer G W U B (j+1) :=
  fun _ m => step_iff.mpr (.inl m)

theorem layer_sub : layer G W U B j ⊆ U \ W := by
  induction j with
  | zero => exact fun _ m => (source_iff.mp m).1
  | succ j ih => exact fun _ m => (step_iff.mp m).elim (fun h => ih h) And.left

end HasseJump.Clique.Search.Probe
