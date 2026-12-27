import MathProofs.HasseJump.SlotShadowTape
import MathProofs.HasseJump.Storage

/-! # Storage for the reverse scan, including malformed tapes -/
namespace HasseJump.Clique.Slots.Syntax.Shadows
open HasseTreedepth Param
open Binary (Word)
open Frontier.Transfer (listBudget listBudget_bound)

private def Fits (k m : ℕ) (fs : List Word) :=
  fs.length ≤ m ∧ ∀ f ∈ fs, f.length ≤ k*k

private theorem pending_fits {k m : ℕ} {fs : List Word} (fit : Fits k m fs) (p : OpCode) :
    Fits k (m+2) (pending k fs p) := by
  have top : (fs.getD 0 []).length ≤ k*k := by
    cases fs with
    | nil => exact Nat.zero_le _
    | cons f fs => exact fit.2 f List.mem_cons_self
  have len : fs.tail.length ≤ m := by
    cases fs with
    | nil => exact Nat.zero_le _
    | cons f fs => exact Nat.le_of_succ_le fit.1
  have rest : ∀ f ∈ fs.tail, f.length ≤ k*k := by
    cases fs with
    | nil => simp
    | cons g gs => exact fun f h => fit.2 f (List.mem_cons_of_mem g h)
  have a : (repaint k (fs.getD 0 []) p.2.1 p.2.2).length ≤ k*k :=
    (Machine.square_length _ _).le
  have b : (insertPair k (fs.getD 0 []) p.2.1 p.2.2).length ≤ k*k :=
    (Machine.square_length _ _).le
  have branch {x y : List Word} (d : Bool) (u : Fits k (m+2) x) (v : Fits k (m+2) y) :
      Fits k (m+2) (bif d then x else y) := by cases d <;> assumption
  unfold pending
  refine branch _ ?_ (branch _ ?_ (branch _ ?_ ⟨by omega,rest⟩))
  · refine ⟨by rw [List.length_cons,List.length_cons]; omega,?_⟩
    rw [List.forall_mem_cons,List.forall_mem_cons]
    exact ⟨top,top,rest⟩
  · refine ⟨by rw [List.length_cons]; omega,?_⟩
    rw [List.forall_mem_cons]
    exact ⟨a,rest⟩
  · refine ⟨by rw [List.length_cons]; omega,?_⟩
    rw [List.forall_mem_cons]
    exact ⟨b,rest⟩

private theorem emit_bound (k : ℕ) (s : State) (p : OpCode) :
    csize (emit k s p) ≤ csize s.2 + csize p + 1 := by
  unfold emit
  cases (decide (p.1 = 4) && Machine.cell k (s.1.getD 0 []) p.2.1 p.2.2) <;>
    simp only [Bool.cond_true,Bool.cond_false,csize_cons] <;> omega

private theorem invariant (k : ℕ) (xs : Tape) :
    Fits k (2*xs.length+1) (scan k xs).1 ∧ csize (scan k xs).2 ≤ csize xs := by
  induction xs using List.reverseRecOn with
  | nil =>
    change Fits k 1 [[]] ∧ csize ([] : Tape) ≤ csize ([] : Tape)
    simp [Fits]
  | append_singleton xs p ih =>
    have next : scan k (xs ++ [p]) = step k (scan k xs) p := by
      rw [scan,scan,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [next,List.length_append,List.length_singleton,
      show 2*(xs.length+1)+1 = 2*xs.length+1+2 by omega]
    refine ⟨pending_fits ih.1 p,(emit_bound k (scan k xs) p).trans ?_⟩
    have add := csize_append xs [p]
    rw [csize_cons,csize_nil] at add
    have prev := ih.2
    omega

theorem scan_size (k : ℕ) (xs : Tape) :
    csize (scan k xs) ≤ listBudget (2*xs.length+1) (3*(k*k)+1) + csize xs + 1 := by
  obtain ⟨⟨len,fit⟩,out⟩ := invariant k xs
  have stack : csize (scan k xs).1 ≤ listBudget (2*xs.length+1) (3*(k*k)+1) :=
    listBudget_bound len fun f hf =>
      (csize_bools f).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (fit f hf)) 1)
  exact Nat.add_le_add_right (Nat.add_le_add stack out) 1

end HasseJump.Clique.Slots.Syntax.Shadows
