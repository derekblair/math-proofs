import MathProofs.PolyspacePoset.PrintWords
import MathProofs.PolyspacePoset.PrintColumns

/-! Compile the adder by iterating the column printers twice.
The second pass compacts the results in reverse order. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

theorem raw_adder (a i b k : ℕ) (c : Formula) :
    rawCode (adder a i b c k) =
      pieces k (addOpen a i b k c) ++ [.empty] ++ backs k (addClose b k) := by
  induction k generalizing a i b c with
  | zero => rfl
  | succ k ih =>
    have l : pieces k (fun j => addOpen a i b (k+1) c (j+1)) =
        pieces k (addOpen (a+1) (i+1) (b+(k+1)+1) k (.bit b)) :=
      pieces_congr (fun j h => add_open_step a i b k j c h)
    have r : backs k (fun j => addClose b (k+1) (j+1)) =
        backs k (addClose (b+(k+1)+1) k) :=
      backs_congr (fun j h => add_close_step b k j h)
    rw [pieces_succ,backs_succ,l,r,adder]
    simp only [call,rawCode,ih,addOpen,addClose,incoming,show ∀ n, column b n 0 = b by
      intro n; simp [column],lt_self_iff_false,ite_false,Nat.add_zero,Nat.sub_zero,
      pairSource,List.append_assoc,List.cons_append]

variable {X : Type} {W : Scope X} {a i b k j : X → ℕ}

theorem Makes.column (hb : Makes W b) (hk : Makes W k) (hj : Makes W j) :
    Makes W (fun x => Builder.column (b x) (k x) (j x)) :=
  hb.add ((hj.mul hk.succ).sub (hj.mul (hj.sub (Makes.const _ 1))).half)

theorem Makes.addOpen (ha : Makes W a) (hi : Makes W i) (hb : Makes W b)
    (hk : Makes W k) (hj : Makes W j) :
    PrintsAt W (fun x => Builder.addOpen (a x) (i x) (b x) (k x) (.const false) (j x)) := by
  have d := hb.column hk hj
  have u := (ha.add hj).bit
  have v := (hi.add hj).bit
  have c := FormulaAt.select hj (hb.column hk (hj.sub (Makes.const W 1))).bit
    (FormulaAt.const W false)
  have low := ((u.odd v).odd c) _ (d.add (hk.sub hj))
  exact (((u.major v c) _ d).cat ((low.cons .seq).cons .seq)).cons .seq

theorem Makes.adder (ha : Makes W a) (hi : Makes W i) (hb : Makes W b) (hk : Makes W k) :
    PrintsAt W (fun x => rawCode (Store.adder (a x) (i x) (b x) (.const false) (k x))) := by
  simp only [raw_adder]
  refine PrintsAt.cat (PrintsAt.cat (hk.loop _ ?_) (PrintsAt.fixed _ [.empty]))
    (hk.reverseLoop _ ?_)
  · intro c hc
    have e := binding hc k
    exact (ha.pull e).addOpen (hi.pull e) (hb.pull e) (hk.pull e) (hk.index c)
  · intro c hc
    have e := binding hc k
    have j := hk.reverseIndex hc
    have d := (hb.pull e).column (hk.pull e) j
    have l := (hk.pull e).sub j
    exact (d.add l).transfer d l

end PolyspacePoset.Store.Physical.Builder
