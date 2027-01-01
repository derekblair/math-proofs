import MathProofs.HasseJump.SignedIntervalWinners

/-! # Bitwise agreement on every bounded count and on the whole cursor

The full square fixes the length of a count word. Equality of values thus
gives equality of the words read by the binary cursor, even when its own
argument is malformed or padded.
-/

namespace HasseJump.Clique.Active.Interval
open HasseTreedepth Param CountProgram
open Targets (Source template)
open Binary (Word value pairs)
open SignedDecisions (bit)

theorem equal_word {u v : Word} (len : u.length = v.length)
    (h : value u = value v) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons b u ih =>
    cases v with
    | nil => simp at len
    | cons c v =>
      have l : u.length = v.length := Nat.succ.inj len
      cases b <;> cases c <;> simp only [value,Bool.toNat_true,Bool.toNat_false] at h <;>
        first | (exfalso; omega) | exact congrArg (List.cons _) (ih l (by omega))

private theorem count_length (t : Guarded.Template) (z : Word) :
    (Guarded.count t z).length = t.1*t.1+1 := by
  simp only [Guarded.count,reply,takeB,Guarded.instantiate,List.length_map,List.length_range]

private theorem packet_size (x : Source) : (Biclique.pack x).2.1 = x.1.code.N := rfl

private theorem count_value (x : Source) (z : Word) (h : z.length ≤ x.1.code.N*x.1.code.N) :
    value (Guarded.count (Biclique.pack x).2 z) =
      (PrefixRank.fiber bit (opt x) ((pairs x.1.code.N).zip z).reverse).card :=
  Targets.count_template x.1 x.2 z h

theorem count_eq (x : Source) (z : Word) (h : z.length ≤ x.1.code.N*x.1.code.N) :
    Guarded.count (Biclique.pack (mask x)).2 z = Guarded.count (Biclique.pack x).2 z := by
  refine equal_word ?_ ?_
  · rw [count_length,count_length,packet_size,packet_size]
    rfl
  · let total := fun s : Finset (SignedDecisions.Selection (Fin x.1.code.N)) =>
      (PrefixRank.fiber bit s ((pairs x.1.code.N).zip z).reverse).card
    exact (count_value (mask x) z h).trans
      ((congrArg total (winners_eq x)).trans (count_value x z h).symm)

theorem cursor_steps {m : ℕ} {f g : Word → Word}
    (same : ∀ w : Word, w.length ≤ m → f w = g w)
    (mode : Bool) (arg : Word) (ticks : List ℕ) (s : BinaryIndex.Cursor)
    (h : s.1.length + ticks.length ≤ m) :
    ticks.foldl (BinaryIndex.step f mode arg) s = ticks.foldl (BinaryIndex.step g mode arg) s := by
  induction ticks generalizing s with
  | nil => rfl
  | cons i is ih =>
    have le : (s.1 ++ [false]).length ≤ m := by
      simp only [List.length_cons] at h
      simp only [List.length_append,List.length_singleton]
      omega
    have e : BinaryIndex.step f mode arg s i = BinaryIndex.step g mode arg s i := by
      rw [BinaryIndex.step,BinaryIndex.step,same _ le]
    rw [List.foldl_cons,List.foldl_cons,e]
    apply ih
    simp only [List.length_cons] at h
    simp only [BinaryIndex.step,BinaryIndex.move,List.length_append,List.length_singleton]
    omega

private theorem index_run (t : Guarded.Template) (mode : Bool) (arg : Word) :
    Guarded.index t mode arg = BinaryIndex.run (Guarded.count t) (t.1*t.1) mode arg := rfl

theorem index_eq (x : Source) (mode : Bool) (arg : Word) :
    Guarded.index (Biclique.pack (mask x)).2 mode arg =
      Guarded.index (Biclique.pack x).2 mode arg := by
  rw [index_run,index_run,packet_size,packet_size]
  exact cursor_steps (m := x.1.code.N*x.1.code.N) (count_eq x) mode arg
    (List.range (x.1.code.N*x.1.code.N)) ([],[]) (by simp)

end HasseJump.Clique.Active.Interval
