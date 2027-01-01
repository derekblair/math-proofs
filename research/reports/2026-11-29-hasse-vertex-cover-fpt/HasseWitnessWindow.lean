import HassePackedActions
import HasseWitnessLiteral
import HassePairedSlice

/-! Check windows inside the compressed visits. A window is accepted
exactly when the consecutive words occur at the given absolute address
in the fully literal evidence. The last window can end at halt. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def window (I : Input) (j : ℕ) (zs : List ℕ) :=
  let u := locate I j
  Packed.checkWords pairedCode zs u.1 u.2

private theorem suffix (I : Input) (j : ℕ) (le : j ≤ pairedTicks I) :
    Replay.Linked pairedCode (frameAt I j) ((pairedLog I).drop j)
      (cfg none (slots [] [] [] (encodeCount (count I)))) := by
  have segment := slice_linked I j (pairedTicks I - j) (by omega)
  rw [Nat.add_sub_of_le le, (full_path I).2.2.1] at segment
  have split := paired_log_slice I j 0 (by omega)
  have empty : pairedSlice I j 0 = [] := rfl
  rw [empty, List.append_nil, Nat.add_zero] at split
  have len : (pairedSlice I 0 j).length = j := by
    rw [pairedSlice, List.length_map, List.length_range]
  rw [split, List.drop_left' len]
  exact segment

theorem window_iff (I : Input) (j : ℕ) (le : j ≤ pairedTicks I) (zs : List ℕ) :
    window I j zs = true ↔ ∃ tail, (allCodes I).drop j = zs ++ tail := by
  have links := suffix I j le
  unfold frameAt at links
  rw [allCodes, codes, ← List.map_drop]
  exact Packed.check_words_iff (pc := (locate I j).1) (s := (locate I j).2) links zs

abbrev Probe := ℕ × List ℕ

def audit (I : Input) (y : List Bool) (xs : List Item) (tests : List Probe) :=
  validate I y xs &&
    let n := ticks xs
    tests.all fun p => decide (p.1 ≤ n) && window I p.1 p.2

/-- Neither the expected output nor the probe offsets are trusted.
Only the arithmetic item checker and requested windows are evaluated.
The right side refers to the full-resolution pass. -/
theorem audit_iff (I : Input) (y : List Bool) (xs : List Item) (tests : List Probe) :
    audit I y xs tests = true ↔
      Describes I y xs (some .header) (slots (encodeInput I) [] [] []) (pairedLog I) ∧
      ∀ p ∈ tests, p.1 ≤ pairedTicks I ∧ ∃ tail, (allCodes I).drop p.1 = p.2 ++ tail := by
  simp only [audit, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨ok, all⟩
    rw [(validate_exact ok).2.1] at all
    refine ⟨(validate_iff I y xs).mp ok, fun p mem => ?_⟩
    obtain ⟨le, pass⟩ := all p mem
    exact ⟨le, (window_iff I _ le _).mp pass⟩
  · rintro ⟨report, all⟩
    have ok := (validate_iff I y xs).mpr report
    rw [(validate_exact ok).2.1]
    refine ⟨ok, fun p mem => ?_⟩
    obtain ⟨le, good⟩ := all p mem
    exact ⟨le, (window_iff I _ le _).mpr good⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness
