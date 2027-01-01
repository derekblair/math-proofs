import HasseInteriorPackets

/-! A canonical run list is determined by its expansion, even when
two packet streams cut the same word at different column offsets.
Only the test of the compact lists enters the executable. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Interior
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def canonicalRuns : Runs → Bool
  | [] => true
  | x :: xs => decide (0 < x.2 ∧ xs.head?.map Prod.fst ≠ some x.1) && canonicalRuns xs

private def prependWord (z : ℕ) : Runs → Runs
  | [] => [(z,1)]
  | x :: xs => if z = x.1 then (z,x.2+1) :: xs else (z,1) :: x :: xs

private theorem prepend_run (n z : ℕ) (xs : Runs) (diff : xs.head?.map Prod.fst ≠ some z) :
    (List.replicate (n+1) z).foldr prependWord xs = (z,n+1) :: xs := by
  induction n with
  | zero =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      have ne : z ≠ x.1 := fun h => diff (congrArg some h.symm)
      change prependWord z (x :: xs) = _
      rw [prependWord,ite_eq_right ne]
  | succ n ih =>
    rw [List.replicate_succ,List.foldr_cons,ih,prependWord,ite_eq_left rfl]

private theorem repack (xs : Runs) (ok : canonicalRuns xs = true) :
    (unpack xs).foldr prependWord [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨z,n⟩ := x
    rw [canonicalRuns,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨pos,diff⟩,tail⟩ := ok
    cases n with
    | zero => exact (Nat.lt_irrefl 0 pos).elim
    | succ n =>
      rw [unpack,List.flatMap_cons,List.foldr_append]
      change (List.replicate (n+1) z).foldr prependWord ((unpack xs).foldr prependWord []) = _
      rw [ih tail,prepend_run n z xs diff]

theorem canonical_eq {xs ys : Runs} (left : canonicalRuns xs = true)
    (right : canonicalRuns ys = true) (same : unpack xs = unpack ys) : xs = ys := by
  exact (repack xs left).symm.trans ((congrArg (fun ws => List.foldr prependWord [] ws) same).trans
    (repack ys right))

/-- Acceptance of both compact forms forces equality of each word
and each multiplicity, allowing comparison without expanding any run. -/
theorem strict_runs {I : Input} {keep : ℕ → Bool} {p : Recorder I keep} {a : Passage p}
    {lo hi fuel : ℕ} (ok : readGap p lo hi fuel = some a) (depth : ℕ) {rs : Runs}
    (one : singleRows (strictSlice pairedCode pairedMatch depth (hi-lo) p.state) = some rs)
    (left : canonicalRuns rs = true) (right : canonicalRuns (encode a.parts) = true) :
    rs = encode a.parts := by
  obtain ⟨_,_,_,_,_,words⟩ := strict_replay ok depth
  exact canonical_eq left right (words rs one)

end HasseCounting.Stack.SampleSweep.Segment.Witness.Interior
