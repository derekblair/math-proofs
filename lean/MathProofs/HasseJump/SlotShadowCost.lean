import MathProofs.HasseJump.SlotShadowSize
import MathProofs.HasseJump.StackStep

/-! # The mask scan takes polynomial time on arbitrary coded inputs -/
namespace HasseJump.Clique.Slots.Syntax.Shadows
open HasseTreedepth Param
open Binary (Word)
open Frontier.Transfer (listBudget)
open Frontier.Transfer.Traversal (pts_tail)

variable {M : CostModel} {A : Type} [Code A]
  {K I J X : A → ℕ} {F : A → Word}

private theorem pts_recode (i : PTS M I) (j : PTS M J) (x : PTS M X) :
    PTS M fun q => Term.recode (I q) (J q) (X q) :=
  PTS.ite (c := fun q => X q = I q) (x.beq i) j x

theorem pts_repaint (k : PTS M K) (f : PTS M F) (i : PTS M I) (j : PTS M J) :
    PTS M fun q => repaint (K q) (F q) (I q) (J q) := by
  unfold repaint
  refine Machine.pts_square k ?_
  exact Machine.pts_cell (pts_up k) (pts_up f)
    (pts_recode (pts_up i) (pts_up j) PTS.snd.fst')
    (pts_recode (pts_up i) (pts_up j) PTS.snd.snd')

theorem pts_insertPair (k : PTS M K) (f : PTS M F) (i : PTS M I) (j : PTS M J) :
    PTS M fun q => insertPair (K q) (F q) (I q) (J q) := by
  unfold insertPair
  refine Machine.pts_square k ?_
  exact (Machine.pts_cell (pts_up k) (pts_up f) PTS.snd.fst' PTS.snd.snd').or'
    ((PTS.eq' PTS.snd.fst' (pts_up i)).and' (PTS.eq' PTS.snd.snd' (pts_up j)))

theorem pts_step : PTS M fun q : ℕ × State × OpCode => step q.1 q.2.1 q.2.2 := by
  have k : PTS M fun q : ℕ × State × OpCode => q.1 := PTS.fst
  have s : PTS M fun q : ℕ × State × OpCode => q.2.1 := PTS.snd.fst'
  have p : PTS M fun q : ℕ × State × OpCode => q.2.2 := PTS.snd.snd'
  have i := p.snd'.fst'
  have j := p.snd'.snd'
  have f := PTS.getD' s.fst' (PTS.const 0) []
  have rest := pts_tail s.fst' []
  have tag := fun a : ℕ => PTS.eq' p.fst' (PTS.const a)
  have fork := PTS.cons' f (PTS.cons' f rest)
  have paint := PTS.cons' (pts_repaint k f i j) rest
  have link := PTS.cons' (pts_insertPair k f i j) rest
  have frames := PTS.cond' (tag 2) fork (PTS.cond' (tag 3) paint (PTS.cond' (tag 4) link rest))
  have skip := (tag 4).and' (Machine.pts_cell k f i j)
  exact frames.pair (PTS.cond' skip s.snd' (PTS.cons' p s.snd'))

private def room (n : ℕ) := listBudget (2*n+1) (3*(n*n)+1) + n + 1

private theorem fits_room (k : ℕ) (xs : Tape) {n : ℕ} (hk : k ≤ n) (hx : csize xs ≤ n) :
    csize (scan k xs) ≤ room n := by
  have len : 2*xs.length+1 ≤ 2*n+1 := by have := length_le_csize xs; omega
  have row : 3*(k*k)+1 ≤ 3*(n*n)+1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.mul_le_mul hk hk)) 1
  have stack := Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul len row) len) 1
  exact (scan_size k xs).trans (Nat.add_le_add_right (Nat.add_le_add stack hx) 1)

theorem pts_normalize : PTS M normalize := by
  have n : PolyIn (fun q : ℕ × Tape => csize q) csize := PolyIn.self
  have len := ((PolyIn.const 2).mul n).add (PolyIn.const 1)
  have row := ((PolyIn.const 3).mul (n.mul n)).add (PolyIn.const 1)
  have lim : PolyIn (fun q : ℕ × Tape => room (csize q)) csize :=
    ((((len.mul row).add len).add (PolyIn.const 1)).add n).add (PolyIn.const 1)
  have k : PTS M fun q : ℕ × Tape => q.1 := PTS.fst
  have xs : PTS M fun q : ℕ × Tape => q.2.reverse := Frontier.pts_reverse PTS.snd
  have run : PTS M fun q : ℕ × Tape => scan q.1 q.2.reverse := by
    refine pts_foldl_gen pts_step k (PTS.const ([[]],[])) xs lim ?_
    intro q i _
    have hk : q.1 ≤ csize q := (Nat.le_succ q.1).trans (csize_fst_le q)
    apply fits_room _ _ hk
    have both := csize_append (q.2.reverse.take i) (q.2.reverse.drop i)
    rw [List.take_append_drop] at both
    have full : csize q.2.reverse = csize q.2 := by simp [csize_list]
    have pos := one_le_csize (q.2.reverse.drop i)
    have sz := csize_snd_le q
    omega
  exact k.pair run.snd'

end HasseJump.Clique.Slots.Syntax.Shadows
