import MathProofs.DyadicRank.StoredWordCursorPrice

/-! Consume just the successive column IDs and hit sets. This scan
does not inspect a support row after the merge has emitted its input. -/
noncomputable section
namespace DyadicRank.StoredStream
open StoredWord (gather advance)
open StoredPivot (Step)
variable {I : Type} [LinearOrder I] [Fintype I] {n : ℕ}

def scan (b q : ℕ) :
    List (Fin n × Finset I) → Matrix I I ℕ → List (Step I (Fin n) ℕ) × ℕ
  | [], _ => ([],0)
  | e::es, P =>
    let v := gather b q P e.2
    let a := Bits.pivotScan b (StoredPivot.order I) v.1
    match a.1 with
    | none =>
      let t := scan b q es P
      (t.1,v.2+a.2+t.2)
    | some i =>
      let u := advance b q P v.1 i
      let t := scan b q es u.1.2
      (⟨i,e.1,u.1.1⟩::t.1,v.2+a.2+u.2+t.2)

theorem scan_eq (b q : ℕ) (R : I → Finset (Fin n)) (js : List (Fin n)) (P : Matrix I I ℕ) :
    scan b q (js.map (packet R)) P = StoredWord.scan b q R js P := by
  induction js generalizing P with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons,scan,packet,StoredWord.scan]
    cases e : (Bits.pivotScan b (StoredPivot.order I)
      (gather b q P (StoredPivot.hits R j)).1).1 <;> simp only [ih]

def run (b q : ℕ) (L : I → List (Fin n)) :=
  let a := indexed L
  (scan b q a.1 1,a.2)

theorem run_eq (b q : ℕ) (R : I → Finset (Fin n)) :
    (run b q (sorted R)).1 = StoredWord.run b q R := by
  simp only [run,indexed_eq,(stream_spec R).1,scan_eq,StoredWord.run]

end DyadicRank.StoredStream
