import MathProofs.HasseJump.AnnotationGateEmit

/-! # Running an arbitrary gate program in polynomial time

Even malformed blocks replace at most two old sheets by one sheet
on the fixed grid. The offsets depend only on the tags and the area.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates
open HasseTreedepth Param
open Binary (Word)
open CountProgram.Guarded (pts_allows)
open Frontier.Transfer (listBudget)
open Frontier.Transfer.Traversal (pts_tail)

variable {M : CostModel} {X : Type} [Code X]

theorem pts_cell {f : X → Sheet} {u : X → Key} (hf : PTS M f) (hu : PTS M u) :
    PTS M fun x => cell (f x) (u x) := by
  have eq : Lookup M ℕ := PTS.eq' PTS.fst PTS.snd
  have matchKey : PTS M fun z : X × Key × Word => decide (z.2.1 = u z.1) :=
    (PTS.snd.fst'.pair (pts_up hu)).comp (eq.prod eq)
  have xs := PTS.filter₂ (P := fun x (e : Key × Word) => decide (e.1 = u x)) hf matchKey
  exact (PTS.getD' xs (PTS.const 0) ((0,0),[])).snd'

theorem pts_literal {w p : X → Word} {o : X → ℕ}
    (hw : PTS M w) (ho : PTS M o) (hp : PTS M p) :
    PTS M fun x => literal (w x) (o x) (p x) :=
  PTS.cons' ((hw.pair (pts_guardBits ho hp)).comp pts_allows) (PTS.const [])

abbrev Job := Config × Pile × Block

theorem pts_evaluate : PTS M fun q : Job => evaluate q.1 q.2.1 q.2.2 := by
  have q : PTS M fun x : Job => x := PTS.ident
  have fs := q.snd'.fst'.snd'
  have o := q.snd'.fst'.fst'
  have a := q.snd'.snd'
  have w := q.fst'.snd'.snd'
  have d := q.fst'.snd'.fst'
  have r := PTS.getD' fs (PTS.const 0) []
  have l := PTS.getD' fs (PTS.const 1) []
  have z : PTS M fun x : Job × Line => x.2 := PTS.snd
  have first := pts_literal (pts_up w) (pts_up o) z.snd'.snd'.fst'
  have second := pts_literal (pts_up w) (pts_up (o.add q.fst'.fst'.snd')) z.snd'.snd'.snd'
  have left := pts_cell (pts_up l) z.snd'.fst'.fst'
  have right := pts_cell (pts_up r) z.snd'.fst'.snd'
  have mul := CountWord.pts_times (pts_up d) (CountWord.pts_times (pts_up d) left right)
    (CountWord.pts_times (pts_up d) first second)
  have copy := pts_cell (pts_up r) z.snd'.fst'.fst'
  have ready (n : ℕ) := PTS.le' (PTS.const n) (PTS.length' fs)
  dsimp only [evaluate]
  refine PTS.cond' (PTS.le' a.fst' (PTS.const 1)) ?_
    (PTS.cond' (PTS.eq' a.fst' (PTS.const 2))
      (PTS.cond' (ready 2) ?_ (PTS.const [])) (PTS.cond' (ready 1) ?_ (PTS.const [])))
  · exact PTS.map₂ (F := fun (x : Job) (y : Line) => (y.1,literal x.1.2.2 x.2.1.1 y.2.2.1))
      a.snd' (z.fst'.pair first)
  · exact PTS.map₂ (F := fun (x : Job) (y : Line) => (y.1,CountWord.times x.1.2.1
      (CountWord.times x.1.2.1 (cell (x.2.1.2.getD 1 []) y.2.1.1)
        (cell (x.2.1.2.getD 0 []) y.2.1.2))
      (CountWord.times x.1.2.1 (literal x.1.2.2 x.2.1.1 y.2.2.1)
        (literal x.1.2.2 (x.2.1.1+x.1.1.2) y.2.2.2))))
      a.snd' (z.fst'.pair mul)
  · exact PTS.map₂ (F := fun (x : Job) (y : Line) => (y.1,cell (x.2.1.2.getD 0 []) y.2.1.1))
      a.snd' (z.fst'.pair copy)

theorem pts_step : PTS M fun q : Job => step q.1 q.2.1 q.2.2 := by
  have q : PTS M fun x : Job => x := PTS.ident
  have s := q.snd'.fst'
  have t := q.snd'.snd'.fst'
  have m := q.fst'.fst'.snd'
  have inc := PTS.cond' (PTS.eq' t (PTS.const 1)) (PTS.const 2)
    (PTS.cond' (PTS.eq' t (PTS.const 2)) (m.add m) (PTS.const 0))
  have tail := pts_tail s.snd' []
  have rest := PTS.cond' (PTS.le' t (PTS.const 1)) s.snd'
    (PTS.cond' (PTS.eq' t (PTS.const 2)) (pts_tail tail []) tail)
  have eq : Lookup M ℕ := PTS.eq' PTS.fst PTS.snd
  have frame := pts_pack q.fst'.snd'.fst' q.fst'.fst'.fst' pts_evaluate (eq.prod eq)
  exact (s.fst'.add inc).pair (PTS.cons' frame rest)

noncomputable def extra (c : Config) :=
  let g := csize c.1.1
  listBudget g (g + 3*c.2.1 + 2) + 2*c.1.2 + 3

theorem step_size (c : Config) (s : Pile) (a : Block) :
    csize (step c s a) ≤ csize s + extra c := by
  have le : delta c.1.2 a.1 ≤ 2*c.1.2 + 2 := by
    unfold delta
    cases decide (a.1 = 1) <;> cases decide (a.1 = 2) <;>
      simp only [Bool.cond_true,Bool.cond_false] <;> omega
  have tail (zs : List Sheet) : csize zs.tail ≤ csize zs := by
    cases zs with
    | nil => exact le_rfl
    | cons x xs => rw [List.tail_cons,csize_cons]; omega
  have kept : csize (keep s.2 a.1) ≤ csize s.2 := by
    unfold keep
    cases decide (a.1 ≤ 1) <;> cases decide (a.1 = 2) <;>
      first | exact le_rfl | exact tail s.2 | exact (tail s.2.tail).trans (tail s.2)
  have frame := pack_size c.2.1 c.1.1 (evaluate c s a)
  have sz : csize s = s.1+1 + csize s.2 + 1 := rfl
  rw [step,csize_prod,csize_nat,csize_cons]
  dsimp only [extra]
  omega

theorem run_size (c : Config) (xs : List Block) :
    csize (xs.foldl (step c) (0,[])) ≤ 3 + xs.length * extra c := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs a ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_singleton,Nat.succ_mul,← Nat.add_assoc]
    exact (step_size c _ a).trans (Nat.add_le_add_right ih _)

theorem pts_run : PTS M fun q : Config × List Block => q.2.foldl (step q.1) (0,[]) := by
  have c : PTS M fun q : Config × List Block => q.1 := PTS.fst
  have g := c.fst'.fst'.2
  have d : PolyIn (fun q : Config × List Block => q.1.2.1) csize :=
    c.snd'.fst'.2.mono fun _ => Nat.le_succ _
  have m : PolyIn (fun q : Config × List Block => q.1.1.2) csize :=
    c.fst'.snd'.2.mono fun _ => Nat.le_succ _
  have row := (g.add ((PolyIn.const 3).mul d)).add (PolyIn.const 2)
  have frame := ((g.mul row).add g).add (PolyIn.const 1)
  have inc : PolyIn (fun q : Config × List Block => extra q.1) csize :=
    (frame.add ((PolyIn.const 2).mul m)).add (PolyIn.const 3)
  have len : PolyIn (fun q : Config × List Block => q.2.length) csize :=
    PolyIn.self.mono fun q => (length_le_csize _).trans (csize_snd_le q)
  refine pts_foldl_gen pts_step PTS.fst (PTS.const (0,[])) PTS.snd
    ((PolyIn.const 3).add (len.mul inc)) ?_
  intro q i _
  apply (run_size q.1 (q.2.take i)).trans
  rw [List.length_take]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_right _ _)) _

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates
