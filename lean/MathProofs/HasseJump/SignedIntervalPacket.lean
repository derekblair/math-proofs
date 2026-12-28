import MathProofs.HasseJump.SignedIntervalCursor
import MathProofs.HasseJump.SignedIntervalProbe

/-! # One reusable template with the original order as its output decoder

Only the numerical template can come from the thinned order. The
realizing extension must always be generated from the input order.
All replies, including rejections, agree with full-order compilation.
-/

namespace HasseJump.Clique.Active.Interval
open HasseTreedepth Param CountProgram
open Binary (Word)
open Targets (Source)

def chosen (x : Source) := bif originalFirst x then x else mask x

def build (x : Source) : Biclique.Packet := (x.1.code,(Biclique.pack (chosen x)).2)

def deliver (u : Source × Biclique.Batch) :=
  let q := build u.1
  (q,Biclique.reply q u.2)

variable (x : Source)

theorem count_same (z : Word) (h : z.length ≤ x.1.code.N*x.1.code.N) :
    Guarded.count (build x).2 z = Guarded.count (Biclique.pack x).2 z := by
  unfold build chosen
  cases originalFirst x
  · exact count_eq x z h
  · rfl

theorem index_same (mode : Bool) (z : Word) :
    Guarded.index (build x).2 mode z = Guarded.index (Biclique.pack x).2 mode z := by
  unfold build chosen
  cases originalFirst x
  · exact index_eq x mode z
  · rfl

theorem ask_same (z : Word) :
    Biclique.ask (build x) z = Biclique.ask (Biclique.pack x) z := by
  unfold Biclique.ask
  by_cases h : z.length ≤ x.1.code.N*x.1.code.N
  · rw [count_same x z h] <;> rfl
  · have no : ¬z.length ≤ Biclique.area (build x) := h
    have no' : ¬z.length ≤ Biclique.area (Biclique.pack x) := h
    simp only [decide_eq_false no,decide_eq_false no',Bool.cond_false]

theorem member_same (z : Word) :
    Biclique.member (build x) z = Biclique.member (Biclique.pack x) z := by
  unfold Biclique.member
  by_cases h : z.length = x.1.code.N*x.1.code.N
  · rw [count_same x z h.le] <;> rfl
  · have no : z.length ≠ Biclique.area (build x) := h
    have no' : z.length ≠ Biclique.area (Biclique.pack x) := h
    simp only [decide_eq_false no,decide_eq_false no',Bool.false_and]

theorem rank_same (z : Word) :
    Biclique.rank (build x) z = Biclique.rank (Biclique.pack x) z := by
  rw [Biclique.rank,Biclique.rank,member_same,index_same]

theorem seek_same (i : Word) :
    Biclique.seek (build x) i = Biclique.seek (Biclique.pack x) i := by
  simp only [Biclique.seek,Biclique.valid,count_same x [] (Nat.zero_le _),index_same] <;> rfl

theorem reply_same (b : Biclique.Batch) :
    Biclique.reply (build x) b = Biclique.run (x,b) := by
  change Biclique.reply (build x) b = Biclique.reply (Biclique.pack x) b
  rw [Biclique.reply,Biclique.reply,funext (ask_same x),funext (rank_same x),funext (seek_same x)]

end HasseJump.Clique.Active.Interval
