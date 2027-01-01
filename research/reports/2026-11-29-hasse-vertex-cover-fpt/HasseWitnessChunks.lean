import HasseWitnessWindow

/-! A complete submission may be split into independently readable
windows of arbitrary sizes. Only the address crosses a cut. In
particular no worker has to trust a predecessor's terminal store. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def parts (I : Input) (n : ℕ) : ℕ → List (List ℕ) → Bool
  | j, [] => j == n
  | j, zs :: rest =>
    decide (j ≤ n) && window I j zs && parts I n (j+zs.length) rest

private theorem after_words {orig zs tail : List ℕ} {j : ℕ}
    (eq : orig.drop j = zs ++ tail) : orig.drop (j+zs.length) = tail := by
  rw [← List.drop_drop, eq, List.drop_left' (show zs.length = zs.length from rfl)]

theorem parts_iff (I : Input) (j : ℕ) (chunks : List (List ℕ)) :
    parts I (pairedTicks I) j chunks = true ↔
      j ≤ pairedTicks I ∧ (allCodes I).drop j = chunks.flatten := by
  have len := (capture_all I).2
  induction chunks generalizing j with
  | nil =>
    rw [parts, beq_iff_eq, List.flatten_nil]
    constructor
    · intro eq
      exact ⟨eq.le, List.drop_eq_nil_of_le (len.trans eq.symm).le⟩
    · rintro ⟨le, eq⟩
      have size := congrArg List.length eq
      rw [List.length_drop, len, List.length_nil] at size
      omega
  | cons zs chunks ih =>
    rw [parts, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.flatten_cons]
    constructor
    · rintro ⟨⟨le, ok⟩, passed⟩
      obtain ⟨_, rest⟩ := (ih (j + zs.length)).mp passed
      obtain ⟨tail, eq⟩ := (window_iff I j le zs).mp ok
      rw [after_words eq] at rest
      exact ⟨le, by rw [eq, rest]⟩
    · rintro ⟨le, eq⟩
      have size := congrArg List.length eq
      rw [List.length_drop, len, List.length_append] at size
      refine ⟨⟨le, (window_iff I j le zs).mpr ⟨_, eq⟩⟩, (ih (j + zs.length)).mpr ?_⟩
      exact ⟨by omega, after_words eq⟩

def checkAll (I : Input) (y : List Bool) (xs : List Item) (chunks : List (List ℕ)) :=
  validate I y xs && parts I (ticks xs) 0 chunks

/-- Equivalence to issuing one original instruction per action word
from the encoded input, including the final transition into halt.
Zero-length chunks are harmless even at the very end. -/
theorem check_all_iff (I : Input) (y : List Bool) (xs : List Item)
    (chunks : List (List ℕ)) :
    checkAll I y xs chunks = true ↔
      validate I y xs = true ∧ validate I y (chunks.flatten.map Item.one) = true := by
  rw [checkAll, Bool.and_eq_true, literal_iff]
  constructor
  · rintro ⟨ok, passed⟩
    rw [(validate_exact ok).2.1, parts_iff, List.drop_zero] at passed
    exact ⟨ok, (validate_exact ok).1, passed.2.symm⟩
  · rintro ⟨ok, _, same⟩
    rw [(validate_exact ok).2.1, parts_iff, List.drop_zero]
    exact ⟨ok, Nat.zero_le _, same.symm⟩

theorem complete_chunks {I : Input} {y : List Bool} {xs : List Item}
    (ok : validate I y xs = true) (chunks : List (List ℕ)) :
    checkAll I y xs chunks = true ↔
      chunks.flatten = (walkPaired I capture []).1.2.reverse := by
  rw [check_all_iff, literal_iff, (capture_all I).1]
  exact ⟨fun h => h.2.2, fun eq => ⟨ok, (validate_exact ok).1, eq⟩⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness
