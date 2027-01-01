import MathProofs.DyadicRank.FlatSurveyPrice
import MathProofs.DyadicRank.FlatBiasReceipt

/-! The editor uses coordinates relative to the end of the digit
prefix. Supply only the width and bias returned by the two heads. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey
open Arena (Word)
open Cache.Slots.Deferred (cursorWidth)
variable {ops : List Op} {w : ℕ}

def serve (s : List Unit) (prior : ℕ) (ops : List Op) : (Bool × Deck) × ℕ :=
  let r := biasedRun (port s).1 (port s).2 blank ops
  (r.1,prior+setup s+r.2)

theorem serve_eq (s : List Unit) (prior : ℕ) (ops : List Op) :
    serve s prior ops =
      let r := limited (cursorWidth (capacity s)) (capacity s) ops
      (r.1,prior+setup s+r.2) := by
  simp only [serve,port_eq,limited]

theorem serve_iff (s : List Unit) (prior : ℕ) (ho : positive ops) :
    (serve s prior ops).1.1 = true ↔
      footprint ops + cursorWidth (footprint ops) ≤ s.length := by
  rw [serve_eq,← capacity_iff]
  exact limited_iff (Packed.vertex_fit (capacity s)) ho

theorem serve_exact (s : List Unit) (prior : ℕ) (ho : positive ops) :
    ∃ front rest, ops = front ++ rest ∧ footprint front ≤ capacity s ∧
      Beyond (capacity s) front rest ∧
      serve s prior ops = ((ranAll rest,view (afterFront front)),
        prior+setup s+exactFee (cursorWidth (capacity s)) front rest) := by
  obtain ⟨front,rest,he,hf,hg⟩ := capacity_split ho (capacity s)
  subst ops
  refine ⟨front,rest,rfl,hf,hg,?_⟩
  rw [serve_eq,limited,biased_exact (Packed.vertex_fit (capacity s)) ho hf hg]

theorem serve_space (s : List Unit) (prior : ℕ) (ho : positive ops) :
    (port s).1 + (serve s prior ops).1.2.tape.length ≤ s.length := by
  obtain ⟨front,rest,he,hf,_,hg⟩ := serve_exact s prior ho
  subst ops
  have hl := (from_zero (positive_parts ho).1).1
  have hb := (bracket s).1
  rw [port_eq,hg]
  change cursorWidth (capacity s) + (drive (beginAt #[]) front).1.data.toList.length ≤ s.length
  rw [Array.length_toList,hl]
  omega

theorem serve_checkout (s : List Unit) (prior : ℕ) (hw : 0 < w) (x : Word w)
    (ho : positive ops) (hi : Op.drop 0 ∉ ops) :
    let d := (serve s prior (.put w x :: ops)).1.2
    (checkout d.slots d.bits d.tape 0 w).1.1 = some x ↔
      cursorWidth w+w + cursorWidth (cursorWidth w+w) ≤ s.length := by
  rw [serve_eq,← capacity_iff]
  exact limited_checkout (Packed.vertex_fit (capacity s)) hw x ho hi

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey
