import MathProofs.DyadicRank.FlatGaugeMeasure
import MathProofs.DyadicRank.FlatBiasReceipt

/-! Feed the written counter digits directly to the reservation port.
Insufficient counter space stops the service before the first command.
The bill includes an arbitrary carried-in charge. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge
open Arena (Word)
open Cache.Slots.Deferred (cursorWidth)
variable {a s : List Unit} {ops : List Op} {w : ℕ}

def runMeasured (a s : List Unit) (prior : ℕ) (ops : List Op) : (Bool × Deck) × ℕ :=
  let t := measure a s
  match t.1 with
  | none => ((false,blank),prior+t.2)
  | some xs =>
    let r := biasedRun xs.length (code xs) blank ops
    (r.1,prior+t.2+r.2)

theorem runMeasured_ok (ha : s.length < 2^a.length) (prior : ℕ) (ops : List Op) :
    runMeasured a s prior ops =
      let r := limited (cursorWidth s.length) s.length ops
      (r.1,prior+(sweep s).2+r.2) := by
  obtain ⟨hl,hb,_⟩ := port_eq s
  simp only [runMeasured,measure_ok a s ha,hl,hb,limited]

theorem runMeasured_full (ha : 2^a.length ≤ s.length) (prior : ℕ) (ops : List Op) :
    runMeasured a s prior ops = ((false,blank),prior+(measure a s).2) := by
  simp only [runMeasured,(measure_full a s ha).1]

theorem runMeasured_iff (a s : List Unit) (prior : ℕ) (ho : positive ops) :
    (runMeasured a s prior ops).1.1 = true ↔ s.length < 2^a.length ∧ footprint ops ≤ s.length := by
  by_cases ha : s.length < 2^a.length
  · rw [runMeasured_ok ha, and_iff_right ha]
    exact limited_iff (Packed.vertex_fit s.length) ho
  · rw [runMeasured_full (le_of_not_gt ha)]
    exact iff_of_false (fun e => by cases e) (fun h => ha h.1)

theorem runMeasured_exact (ha : s.length < 2^a.length) (prior : ℕ) (ho : positive ops) :
    ∃ front rest, ops = front ++ rest ∧ footprint front ≤ s.length ∧
      Beyond s.length front rest ∧
      runMeasured a s prior ops = ((ranAll rest,view (afterFront front)),
        prior+(sweep s).2+exactFee (cursorWidth s.length) front rest) := by
  obtain ⟨front,rest,he,hf,hg⟩ := capacity_split ho s.length
  subst ops
  refine ⟨front,rest,rfl,hf,hg,?_⟩
  rw [runMeasured_ok ha,limited,biased_exact (Packed.vertex_fit s.length) ho hf hg]

theorem runMeasured_checkout (a s : List Unit) (prior : ℕ) (hw : 0 < w) (x : Word w)
    (ho : positive ops) (hi : Op.drop 0 ∉ ops) :
    let d := (runMeasured a s prior (.put w x :: ops)).1.2
    (checkout d.slots d.bits d.tape 0 w).1.1 = some x ↔
      s.length < 2^a.length ∧ cursorWidth w+w ≤ s.length := by
  by_cases ha : s.length < 2^a.length
  · rw [runMeasured_ok ha, and_iff_right ha]
    exact limited_checkout (Packed.vertex_fit s.length) hw x ho hi
  · rw [runMeasured_full (le_of_not_gt ha)]
    exact iff_of_false (show none ≠ some x from fun h => by cases h) (fun h => ha h.1)

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge
