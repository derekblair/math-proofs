import MathProofs.DyadicRank.FlatGaugeScout
import MathProofs.DyadicRank.FlatGaugeRun

/-! The forward pass saves the two moves and one inspection for
every skipped step of a failed measurement. All successfully
measured runs have the same state and charge. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge
variable {a s : List Unit}

theorem scout_eq (a s : List Unit) :
    (scout a s []).1 = (measure a s).1 ∧
      (scout a s []).2 + 3*(s.length-(2^a.length-1)) = (measure a s).2 := by
  by_cases ha : s.length < 2^a.length
  · have h := scout_ok a s [] ha
    rw [List.append_nil] at h
    dsimp only [sweep] at h
    rw [measure_ok a s ha]
    exact ⟨h.1,by dsimp only; omega⟩
  · have hf := le_of_not_gt ha
    have hp : 0 < 2^a.length := by positivity
    have h := scout_full a s [] hp hf
    dsimp only [sweep] at h
    obtain ⟨hv,hc⟩ := measure_full a s hf
    exact ⟨h.1.trans hv.symm,by omega⟩

def runEarly (a s : List Unit) (prior : ℕ) (ops : List Op) : (Bool × Deck) × ℕ :=
  let t := scout a s []
  match t.1 with
  | none => ((false,blank),prior+t.2)
  | some xs =>
    let r := biasedRun xs.length (code xs) blank ops
    (r.1,prior+t.2+r.2)

theorem runEarly_ok (ha : s.length < 2^a.length) (prior : ℕ) (ops : List Op) :
    runEarly a s prior ops = runMeasured a s prior ops := by
  obtain ⟨he,hc⟩ := scout_eq a s
  have hp : (scout a s []).2 = (measure a s).2 := by omega
  have hs : scout a s [] = measure a s := Prod.ext he hp
  simp only [runEarly,runMeasured,hs,measure_ok a s ha]

theorem runEarly_full (ha : 2^a.length ≤ s.length) (prior : ℕ) (ops : List Op) :
    (runEarly a s prior ops).1 = (false,blank) ∧
      (runEarly a s prior ops).2 + a.length = prior+9*(2^a.length-1)+2 := by
  obtain ⟨he,hc⟩ := scout_eq a s
  obtain ⟨hv,hf⟩ := measure_full a s ha
  simp only [runEarly,he,hv]
  exact ⟨trivial,by omega⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge
