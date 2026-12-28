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

private theorem equal_word {u v : Word} (len : u.length = v.length)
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

theorem count_eq (x : Source) (z : Word) (h : z.length ≤ x.1.code.N*x.1.code.N) :
    Guarded.count (Biclique.pack (mask x)).2 z = Guarded.count (Biclique.pack x).2 z := by
  refine equal_word ?_ ?_
  · simp only [Guarded.count,reply,takeB,List.length_map,List.length_range] <;> rfl
  · change value (Guarded.count (template (mask x).1 (mask x).2) z) =
      value (Guarded.count (template x.1 x.2) z)
    rw [Targets.count_template (mask x).1 (mask x).2 z h,Targets.count_template x.1 x.2 z h]
    change (PrefixRank.fiber bit (opt (mask x)) ((pairs x.1.code.N).zip z).reverse).card =
      (PrefixRank.fiber bit (opt x) ((pairs x.1.code.N).zip z).reverse).card
    rw [winners_eq]

private theorem cursor_steps {m : ℕ} {f g : Word → Word}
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

theorem index_eq (x : Source) (mode : Bool) (arg : Word) :
    Guarded.index (Biclique.pack (mask x)).2 mode arg =
      Guarded.index (Biclique.pack x).2 mode arg := by
  exact cursor_steps (m := x.1.code.N*x.1.code.N) (count_eq x) mode arg
    (List.range (x.1.code.N*x.1.code.N)) ([],[]) (by simp)

end HasseJump.Clique.Active.Interval
