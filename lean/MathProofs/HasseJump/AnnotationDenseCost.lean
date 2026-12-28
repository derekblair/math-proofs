import MathProofs.HasseJump.AnnotationDenseGrid

/-! # Machine costs for dense ledger operations

The literal domain is fixed. The two lists entering a product, the
regrouping grid, offsets and coefficient widths are computed inputs.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense
open HasseTreedepth Param
open Binary (Word)
open CountProgram.Guarded (allows pts_allows)
open Circuit (guardBits)

variable {M : CostModel} {X A B : Type} [Code X] [Code A] [Code B]
  {d : X → ℕ} {xs : X → Entries A} {ys : X → Entries B}

theorem pts_collect {test : X → A → Bool} (hd : PTS M d) (hxs : PTS M xs)
    (htest : PTS M fun q : X × A => test q.1 q.2) :
    PTS M fun x => collect (d x) (xs x) (test x) := by
  have keep : PTS M fun q : X × A × Word => test q.1 q.2.1 :=
    (PTS.fst.pair PTS.snd.fst').comp htest
  have terms := PTS.map₂ (F := fun x (a : A × Word) => bif test x a.1 then a.2 else [])
    hxs (PTS.cond' keep PTS.snd.snd' (PTS.const ([] : Word)))
  exact pts_takeB hd (terms.comp Binary.pts_sum)

theorem pts_pack [DecidableEq A] {us : X → List A} (hd : PTS M d) (hus : PTS M us)
    (hxs : PTS M xs) (heq : PTS M fun q : A × A => decide (q.1 = q.2)) :
    PTS M fun x => pack (d x) (us x) (xs x) := by
  have cmp : PTS M fun q : (X × A) × A => decide (q.2 = q.1.2) :=
    (PTS.snd.pair PTS.fst.snd').comp heq
  have cell := pts_collect (test := fun (q : X × A) a => decide (a = q.2))
    (pts_up hd) (pts_up hxs) cmp
  exact PTS.map₂ (F := fun x u => (u,collect (d x) (xs x) (fun a => decide (a = u))))
    hus (PTS.snd.pair cell)

theorem pts_send {g : X → A → B} (hxs : PTS M xs)
    (hg : PTS M fun q : X × A => g q.1 q.2) :
    PTS M fun x => send (xs x) (g x) := by
  have image : PTS M fun q : X × A × Word => g q.1 q.2.1 :=
    (PTS.fst.pair PTS.snd.fst').comp hg
  exact PTS.map₂ (F := fun x (a : A × Word) => (g x a.1,a.2)) hxs (image.pair PTS.snd.snd')

theorem pts_cross (hd : PTS M d) (hxs : PTS M xs) (hys : PTS M ys) :
    PTS M fun x => cross (d x) (xs x) (ys x) := by
  exact PTS.map₂ (F := fun x (z : (A × Word) × B × Word) =>
    ((z.1.1,z.2.1),CountWord.times (d x) z.1.2 z.2.2)) (PTS.product' hxs hys)
    ((PTS.snd.fst'.fst'.pair PTS.snd.snd'.fst').pair
      (CountWord.pts_times (pts_up hd) PTS.snd.fst'.snd' PTS.snd.snd'.snd'))

theorem pts_guardBits {o : X → ℕ} {w : X → Word} (ho : PTS M o) (hw : PTS M w) :
    PTS M fun x => guardBits (o x) (w x) := by
  have pad : PTS M fun x => List.replicate (o x) (true,true) := by
    refine (PTS.map₂ (F := fun _ _ => (true,true)) (PTS.range' ho)
      (PTS.const (true,true))).of_eq fun x => ?_
    induction o x with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.range_succ_eq_map,List.map_cons,List.map_map]
      exact congrArg (List.cons (true,true)) ih
  exact PTS.append' pad (PTS.map₂ (F := fun _ (b : Bool) => (!b,b)) hw
    (PTS.snd.not'.pair PTS.snd))

theorem pts_literals {I : Type} [Fintype I] [Code I] {w : X → Word} {o : X → ℕ}
    {bits : X → I → Word} {key : X → I → A} (hw : PTS M w) (ho : PTS M o)
    (hbits : PTS M fun q : X × I => bits q.1 q.2)
    (hkey : PTS M fun q : X × I => key q.1 q.2) :
    PTS M fun x => literals (w x) (o x) (bits x) (key x) := by
  have pass : PTS M fun q : X × I => allows (w q.1) (guardBits (o q.1) (bits q.1 q.2)) :=
    ((pts_up hw).pair (pts_guardBits (pts_up ho) hbits)).comp pts_allows
  exact PTS.map₂ (F := fun x i => (key x i,[allows (w x) (guardBits (o x) (bits x i))]))
    (PTS.const (Finset.univ : Finset I).toList) (hkey.pair (PTS.cons' pass (PTS.const [])))

end HasseJump.Clique.Verifier.Sparse.Dense
