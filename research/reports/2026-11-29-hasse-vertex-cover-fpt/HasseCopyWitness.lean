import HasseCopyActions
import HasseWitnessWindow

/-! The action words for an entire private interval in four runs.
Only the run lengths depend on the input size. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

private theorem peel {zs : List ℕ} {b z : ℕ} (e : zs[b]? = some z) :
    zs.drop b = z :: zs.drop (b+1) := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp e
  rw [List.drop_eq_getElem_cons lt, eq]

private theorem band (zs : List ℕ) (b n z : ℕ)
    (hits : ∀ i ≤ n, zs[b+i]? = some (if i = n then 5 else z)) :
    zs.drop b = List.replicate n z ++ (5 :: zs.drop (b+(n+1))) := by
  induction n generalizing b with
  | zero => exact peel (hits 0 le_rfl)
  | succ n ih =>
    have first : zs[b]? = some z := by simpa using hits 0 (Nat.zero_le _)
    have more (i : ℕ) (le : i ≤ n) :
        zs[b+1+i]? = some (if i = n then 5 else z) := by
      rw [show b+1+i = b+(i+1) by omega, hits (i+1) (Nat.succ_le_succ le)]
      simp
    rw [peel first, ih (b+1) more, List.replicate_succ, List.cons_append,
      show b+1+(n+1) = b+(n+1+1) by omega]

def copyRuns (w : ℕ) : Replay.Projection.Blocks ℕ :=
  [(w,199), (1,5), (w,39), (1,5)]

theorem copy_bands (I : Input) (h : (Exec.core I).length = 0) :
    let w := Reader.pairWidth 0 I.n
    let b := recordBoundary I.n
    (allCodes I).drop b = Replay.Projection.decode (copyRuns w) ++
      (allCodes I).drop (b+(2*w+2)) := by
  -- Normalize the four runs with the code stream and width still abstract.
  have combine (zs : List ℕ) (b w : ℕ)
      (hits : ∀ i ≤ w, zs[b+i]? = some (if i = w then 5 else 199) ∧
        zs[b+(w+1)+i]? = some (if i = w then 5 else 39)) :
      zs.drop b = Replay.Projection.decode (copyRuns w) ++ zs.drop (b+(2*w+2)) := by
    have fork := band zs b w 199 (fun i hi => (hits i hi).1)
    have move := band zs (b+(w+1)) w 39 (fun i hi => (hits i hi).2)
    rw [move, show b+(w+1)+(w+1) = b+(2*w+2) by omega] at fork
    simpa [Replay.Projection.decode, copyRuns, List.append_assoc] using fork
  exact combine (allCodes I) (recordBoundary I.n) (Reader.pairWidth 0 I.n) (copy_actions I h)

/-- The packed checker would accept the expansion at the absolute
record boundary. The proof only evaluates the four block shapes. -/
theorem copy_window (I : Input) (h : (Exec.core I).length = 0) :
    window I (recordBoundary I.n)
      (Replay.Projection.decode (copyRuns (Reader.pairWidth 0 I.n))) = true := by
  have hit := (copy_actions I h 0 (Nat.zero_le _)).1
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  rw [Nat.add_zero, (capture_all I).2] at lt
  let runs := Replay.Projection.decode (copyRuns (Reader.pairWidth 0 I.n))
  exact (window_iff I (recordBoundary I.n) lt.le runs).mpr
    ⟨(allCodes I).drop (recordBoundary I.n + (2*Reader.pairWidth 0 I.n+2)), copy_bands I h⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness
