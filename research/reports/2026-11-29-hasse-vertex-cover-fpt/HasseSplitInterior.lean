import HasseCanonicalRuns
import HasseAdjacentChecks

/-! Split a live interval into a constant prefix and an arbitrary
literal suffix. The join may lie inside a maximal run. Only the
specification expands the prefix. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Interior
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def mixed (n z : ℕ) (tail : List ℕ) : Runs :=
  encode [.repeated n z,.issued tail]

theorem mixed_words (n z : ℕ) (tail : List ℕ) :
    unpack (mixed n z tail) = List.replicate n z ++ tail := by
  rw [mixed,unpack_encode,List.flatMap_cons,List.flatMap_singleton,Strip.words,Strip.words]

def predictSplit (cut z : ℕ) (tail : List ℕ) (i : ℕ) :=
  if i < cut then z else (tail[i-cut]?).getD 0

variable {I : Input} {keep : ℕ → Bool} {p : Recorder I keep} {a : Passage p}
  {lo cut hi fuel z : ℕ} {tail : List ℕ}

theorem split_word {i : ℕ} (start : lo ≤ cut) (len : tail.length = hi-cut)
    (left : lo ≤ i) (right : i < hi) :
    (List.replicate (cut-lo) z ++ tail)[i-lo]? = some (predictSplit cut z tail i) := by
  rw [predictSplit]
  split
  · rename_i before
    have lt : i-lo < cut-lo := by omega
    rw [List.getElem?_append_left (by rw [List.length_replicate]; exact lt),
      List.getElem?_replicate_of_lt lt]
  · rename_i after
    have lt : i-cut < tail.length := by omega
    rewrite [List.getElem?_append_right (by rw [List.length_replicate]; omega),
      List.length_replicate,show i-lo-(cut-lo) = i-cut by omega,List.getElem?_eq_getElem lt]; rfl

/-- Neither a shortened log nor a suffix with the right histogram
in the wrong order can satisfy the compact comparison. -/
theorem split_spec (ok : readGap p lo hi fuel = some a)
    (mid : lo ≤ cut ∧ cut ≤ hi) (eq : encode a.parts = mixed (cut-lo) z tail) :
    tail.length = hi-cut ∧ ∀ i, lo ≤ i → i < hi →
      (allCodes I)[i]? = some (predictSplit cut z tail i) := by
  obtain ⟨_,_,_,size,step⟩ := complete ok
  rw [eq,mixed_words,List.length_append,List.length_replicate] at size
  have len : tail.length = hi-cut := by omega
  refine ⟨len,?_⟩
  intro i left right
  have word := step (i-lo) (by omega)
  rw [eq,mixed_words,Nat.add_sub_of_le left] at word
  rw [← word]
  exact split_word mid.1 len left right

/-- This includes the empty suffix and permits repeated cuts.
No claim about a native process is used in the implication. -/
theorem split_checks (ok : readGap p lo hi fuel = some a)
    (mid : lo ≤ cut ∧ cut ≤ hi) (eq : encode a.parts = mixed (cut-lo) z tail)
    {f : ℕ → ℕ} (inc : Monotone f) {n : ℕ} (first : f 0 = lo) (last : f n = cut)
    (d e : ℕ) :
    Tandem.checkRanges I d e (fun _ => z) (Tandem.adjacent f n) = true ∧
    Tandem.checkInterval I d e (fun i => (tail[i-cut]?).getD 0) (cut,hi) = true := by
  have each := (split_spec ok mid eq).2
  rw [Tandem.check_adjacent I d e _ inc,first,last,Tandem.check_interval,Tandem.check_interval]
  constructor
  · intro i left right
    rw [each i left (right.trans_le mid.2),predictSplit,ite_eq_left right]
  · intro i left right
    rw [each i (mid.1.trans left) right,predictSplit,ite_eq_right (not_lt.mpr left)]

end HasseCounting.Stack.SampleSweep.Segment.Witness.Interior
