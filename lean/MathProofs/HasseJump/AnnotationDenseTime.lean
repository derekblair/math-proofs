import MathProofs.HasseJump.AnnotationDenseStep
import MathProofs.HasseJump.Storage

/-! # A polynomial bound on the complete fold

The grid size and word width are determined before the fold. Each
step can increase the stack by at most one grid of this size and the
offset by at most two panel lengths plus two.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense
open HasseTreedepth Param
open Slots.Syntax (OpCode Tape)
open Frontier.Transfer (listBudget listBudget_bound)

variable {k : ℕ} {M : CostModel}

theorem pack_size {A : Type} [Code A] [DecidableEq A]
    (d : ℕ) (us : List A) (xs : Entries A) :
    csize (pack d us xs) ≤ listBudget (csize us) (csize us + 3*d + 2) := by
  apply listBudget_bound
  · rw [pack,List.length_map]
    exact length_le_csize _
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    let w := collect d xs (fun x => decide (x = u))
    have b : csize w ≤ 3*d+1 := by
      have le := csize_bools w
      rw [show w.length = d from collect_length _ _ _] at le
      exact le
    change csize u + csize w + 1 ≤ _
    have := csize_le_of_mem hu
    omega

private theorem tail_size (fs : List (Frame k)) : csize fs.tail ≤ csize fs := by
  cases fs with
  | nil => exact le_rfl
  | cons x xs =>
    rw [List.tail_cons,csize_cons]
    omega

private theorem rest_size (fs : List (Frame k)) (a : ℕ) : csize (rest fs a) ≤ csize fs := by
  unfold rest
  cases decide (a ≤ 1) <;> cases decide (a = 2) <;>
    first | exact le_rfl | exact tail_size fs | exact (tail_size fs.tail).trans (tail_size fs)

noncomputable def growth (e : Env k) :=
  let g := csize (grid (Fin k) e.2.1)
  listBudget g (g + 3*e.2.2.1 + 2) + 2*area e.1 + 3

variable [NeZero k]

theorem tick_size (e : Env k) (s : Stack k) (a : OpCode) :
    csize (tick e s a) ≤ csize s + growth e := by
  have le : delta (area e.1) a.1 ≤ 2*area e.1 + 2 := by
    unfold delta
    cases decide (a.1 = 1) <;> cases decide (a.1 = 2) <;> simp only [Bool.cond_true,
      Bool.cond_false] <;> omega
  have kept := rest_size s.2 a.1
  have frame := pack_size e.2.2.1 (grid (Fin k) e.2.1) (candidates e s a)
  have sz : csize s = s.1+1 + csize s.2 + 1 := rfl
  rw [tick,csize_prod,csize_nat,csize_cons]
  dsimp only [growth]
  omega

theorem stack_size (e : Env k) (xs : Tape) :
    csize (xs.foldl (tick e) (0,[])) ≤ 3 + xs.length * growth e := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs a ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_singleton,Nat.succ_mul,← Nat.add_assoc]
    exact (tick_size e _ a).trans (Nat.add_le_add_right ih _)

theorem pts_stack : PTS M fun q : Env k × Tape => q.2.foldl (tick q.1) (0,[]) := by
  have e : PTS M fun q : Env k × Tape => q.1 := PTS.fst
  have g := (pts_grid (k := k) e.snd'.fst').2
  have d : PolyIn (fun q : Env k × Tape => q.1.2.2.1) csize :=
    e.snd'.snd'.fst'.2.mono fun _ => Nat.le_succ _
  have m : PolyIn (fun q : Env k × Tape => area q.1.1) csize :=
    (pts_area e.fst').2.mono fun _ => Nat.le_succ _
  have cell := (g.add ((PolyIn.const 3).mul d)).add (PolyIn.const 2)
  have frame := ((g.mul cell).add g).add (PolyIn.const 1)
  have inc : PolyIn (fun q : Env k × Tape => growth q.1) csize :=
    (frame.add ((PolyIn.const 2).mul m)).add (PolyIn.const 3)
  have len : PolyIn (fun q : Env k × Tape => q.2.length) csize :=
    PolyIn.self.mono fun q => (length_le_csize _).trans (csize_snd_le q)
  refine pts_foldl_gen pts_tick PTS.fst (PTS.const (0,[])) PTS.snd
    ((PolyIn.const 3).add (len.mul inc)) ?_
  intro q i _
  apply (stack_size q.1 (q.2.take i)).trans
  rw [List.length_take]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_right _ _)) _

end HasseJump.Clique.Verifier.Sparse.Dense
