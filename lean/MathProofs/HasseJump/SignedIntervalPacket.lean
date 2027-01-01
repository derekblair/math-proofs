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

/-- An identical order and equal counts through the area bound suffice for
every prefix and membership response, even on words outside that bound. -/
theorem packet_tests (p q : Biclique.Packet) (code : p.1 = q.1)
    (same : ∀ z : Word, z.length ≤ Biclique.area q →
      Guarded.count p.2 z = Guarded.count q.2 z) :
    (∀ z, Biclique.ask p z = Biclique.ask q z) ∧
    (∀ z, Biclique.member p z = Biclique.member q z) := by
  have area : Biclique.area p = Biclique.area q := by
    rw [Biclique.area,Biclique.area,code]
  constructor
  · intro z
    rw [Biclique.ask,Biclique.ask,area]
    by_cases h : z.length ≤ Biclique.area q
    · rw [same z h]
    · rw [decide_eq_false h,Bool.cond_false,Bool.cond_false]
  · intro z
    rw [Biclique.member,Biclique.member,area]
    by_cases h : z.length = Biclique.area q
    · rw [same z h.le]
    · rw [decide_eq_false h,Bool.false_and,Bool.false_and]

theorem ask_same (z : Word) :
    Biclique.ask (build x) z = Biclique.ask (Biclique.pack x) z :=
  (packet_tests (build x) (Biclique.pack x) rfl (count_same x)).1 z

theorem member_same (z : Word) :
    Biclique.member (build x) z = Biclique.member (Biclique.pack x) z :=
  (packet_tests (build x) (Biclique.pack x) rfl (count_same x)).2 z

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
