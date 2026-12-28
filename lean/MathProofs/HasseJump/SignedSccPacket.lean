import MathProofs.HasseJump.SignedSccOrder
import MathProofs.HasseJump.SignedIntervalPacket

/-! # Reusing the interval packet after separating strong components

The original order must accompany the template even when every vertex
is active. A list refining a winning matrix on the cut order alone
need not respect a single comparison between distinct components.
-/

namespace HasseJump.Clique.Active.Scc
open HasseTreedepth Param CountProgram
open Targets (Source template)
open Binary (Word value pairs)
open SignedDecisions (bit)

def build (x : Source) : Biclique.Packet := (x.1.code,(Interval.build (cut x)).2)

def deliver (u : Source × Biclique.Batch) :=
  let q := build u.1
  (q,Biclique.reply q u.2)

variable (x : Source)

theorem count_same (z : Word) (h : z.length ≤ x.1.code.N*x.1.code.N) :
    Guarded.count (build x).2 z = Guarded.count (Biclique.pack x).2 z := by
  refine (Interval.count_same (cut x) z h).trans ?_
  refine Interval.equal_word ?_ ?_
  · simp only [Guarded.count,reply,takeB,List.length_map,List.length_range] <;> rfl
  · change value (Guarded.count (template (cut x).1 (cut x).2) z) =
      value (Guarded.count (template x.1 x.2) z)
    rw [Targets.count_template (cut x).1 (cut x).2 z h,Targets.count_template x.1 x.2 z h]
    change (PrefixRank.fiber bit (opt (cut x)) ((pairs x.1.code.N).zip z).reverse).card =
      (PrefixRank.fiber bit (opt x) ((pairs x.1.code.N).zip z).reverse).card
    rw [winners_eq]

theorem index_same (mode : Bool) (z : Word) :
    Guarded.index (build x).2 mode z = Guarded.index (Biclique.pack x).2 mode z :=
  Interval.cursor_steps (m := x.1.code.N*x.1.code.N) (count_same x) mode z
    (List.range (x.1.code.N*x.1.code.N)) ([],[]) (by simp)

theorem reply_same (b : Biclique.Batch) :
    Biclique.reply (build x) b = Biclique.run (x,b) := by
  have ask (z : Word) : Biclique.ask (build x) z = Biclique.ask (Biclique.pack x) z := by
    unfold Biclique.ask
    by_cases h : z.length ≤ x.1.code.N*x.1.code.N
    · rw [count_same x z h] <;> rfl
    have a : ¬z.length ≤ Biclique.area (build x) := h
    have c : ¬z.length ≤ Biclique.area (Biclique.pack x) := h
    simp only [decide_eq_false a,decide_eq_false c,Bool.cond_false]
  have mem (z : Word) : Biclique.member (build x) z = Biclique.member (Biclique.pack x) z := by
    unfold Biclique.member
    by_cases h : z.length = x.1.code.N*x.1.code.N
    · rw [count_same x z h.le] <;> rfl
    have a : z.length ≠ Biclique.area (build x) := h
    have c : z.length ≠ Biclique.area (Biclique.pack x) := h
    simp only [decide_eq_false a,decide_eq_false c,Bool.false_and]
  have rank (z : Word) : Biclique.rank (build x) z = Biclique.rank (Biclique.pack x) z := by
    rw [Biclique.rank,Biclique.rank,mem,index_same]
  have seek (i : Word) : Biclique.seek (build x) i = Biclique.seek (Biclique.pack x) i := by
    simp only [Biclique.seek,Biclique.valid,count_same x [] (Nat.zero_le _),index_same] <;> rfl
  change Biclique.reply (build x) b = Biclique.reply (Biclique.pack x) b
  rw [Biclique.reply,Biclique.reply,funext ask,funext rank,funext seek]

end HasseJump.Clique.Active.Scc
