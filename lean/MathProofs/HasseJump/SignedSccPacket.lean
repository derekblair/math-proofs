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

private theorem count_length (t : Guarded.Template) (z : Word) :
    (Guarded.count t z).length = t.1*t.1+1 := by
  simp only [Guarded.count,reply,takeB,Guarded.instantiate,List.length_map,List.length_range]

private theorem packet_size (x : Source) : (Biclique.pack x).2.1 = x.1.code.N := rfl

private theorem count_value (x : Source) (z : Word) (h : z.length ≤ x.1.code.N*x.1.code.N) :
    value (Guarded.count (Biclique.pack x).2 z) =
      (PrefixRank.fiber bit (opt x) ((pairs x.1.code.N).zip z).reverse).card :=
  Targets.count_template x.1 x.2 z h

private theorem packed_count (x : Source) (z : Word) (h : z.length ≤ x.1.code.N*x.1.code.N) :
    Guarded.count (Biclique.pack (cut x)).2 z = Guarded.count (Biclique.pack x).2 z := by
  refine Interval.equal_word ?_ ?_
  · rw [count_length,count_length,packet_size,packet_size]
    rfl
  · let total := fun s : Finset (SignedDecisions.Selection (Fin x.1.code.N)) =>
      (PrefixRank.fiber bit s ((pairs x.1.code.N).zip z).reverse).card
    exact (count_value (cut x) z h).trans
      ((congrArg total (winners_eq x)).trans (count_value x z h).symm)

private theorem index_run (t : Guarded.Template) (mode : Bool) (arg : Word) :
    Guarded.index t mode arg = BinaryIndex.run (Guarded.count t) (t.1*t.1) mode arg := rfl

variable (x : Source)

theorem count_same (z : Word) (h : z.length ≤ x.1.code.N*x.1.code.N) :
    Guarded.count (build x).2 z = Guarded.count (Biclique.pack x).2 z := by
  exact (Interval.count_same (cut x) z h).trans (packed_count x z h)

theorem index_same (mode : Bool) (z : Word) :
    Guarded.index (build x).2 mode z = Guarded.index (Biclique.pack x).2 mode z := by
  refine (Interval.index_same (cut x) mode z).trans ?_
  rw [index_run,index_run,packet_size,packet_size]
  exact Interval.cursor_steps (m := x.1.code.N*x.1.code.N) (packed_count x) mode z
    (List.range (x.1.code.N*x.1.code.N)) ([],[]) (by simp)

theorem reply_same (b : Biclique.Batch) :
    Biclique.reply (build x) b = Biclique.run (x,b) := by
  obtain ⟨ask,mem⟩ := Interval.packet_tests (build x) (Biclique.pack x) rfl (count_same x)
  have rank (z : Word) : Biclique.rank (build x) z = Biclique.rank (Biclique.pack x) z := by
    rw [Biclique.rank,Biclique.rank,mem,index_same]
  have seek (i : Word) : Biclique.seek (build x) i = Biclique.seek (Biclique.pack x) i := by
    simp only [Biclique.seek,Biclique.valid,count_same x [] (Nat.zero_le _),index_same] <;> rfl
  change Biclique.reply (build x) b = Biclique.reply (Biclique.pack x) b
  rw [Biclique.reply,Biclique.reply,funext ask,funext rank,funext seek]

end HasseJump.Clique.Active.Scc
