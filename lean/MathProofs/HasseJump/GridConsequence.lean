import MathProofs.HasseJump.GridFlag

/-! # The consequence for the signed batch interface

The model can read the first validity flag in constant time, independent
of the number and sizes of other replies. No output-size hypothesis is
needed for this implication.
-/

namespace HasseJump.Clique.Grid
open HasseTreedepth Param
open Binary (Word)
open Biclique (Output)

theorem flag_time (M : CostModel) : ∃ c, M.Runs flag (fun _ => c) := by
  obtain ⟨a,s⟩ := M.snd (α := List Word) (β := List (Bool × Word) × List Output)
  obtain ⟨b,t⟩ := M.snd (α := List (Bool × Word)) (β := List Output)
  obtain ⟨c,z⟩ := M.const (α := Replies) (0 : ℕ)
  obtain ⟨d,e,atZero⟩ := M.getD ((false,[],[]) : Output)
  obtain ⟨f,first⟩ := M.fst (α := Bool) (β := Word × List ℕ)
  have run := M.comp (M.comp (M.pair (M.comp s t) z) atZero) first
  exact ⟨a+b+c+d*(0+1)^e+f,run⟩

variable {M : CostModel} {d : Bool}

theorem fpt_flag (h : FPTComputable M (batches d) Biclique.run) :
    FPT M (firstValid d) := by
  obtain ⟨t,run,b⟩ := h
  obtain ⟨c,read⟩ := flag_time M
  have const : FPTBound (batches d) (fun _ => c) :=
    ⟨fun _ => c,0,fun _ => by rw [pow_zero,Nat.mul_one]⟩
  exact ⟨fun x => flag (Biclique.run x),fun _ => Iff.rfl,_,M.comp run read,
    WeightedCNF.sum_time b const⟩

theorem collapse (h : FPTComputable M (batches d) Biclique.run) :
    ∀ P, W1 M P → FPT M P := by
  intro P hp
  obtain ⟨r⟩ := hard_flag M d P hp
  exact r.fpt (fpt_flag h)

theorem collapse_score (h : FPT M (scoreProblem d)) :
    ∀ P, W1 M P → FPT M P := by
  intro P hp
  obtain ⟨r⟩ := hard_score M d P hp
  exact r.fpt h

end HasseJump.Clique.Grid
