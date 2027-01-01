import MathProofs.DyadicRank.FlatTrace
import MathProofs.DyadicRank.FlatErase
import MathProofs.DyadicRank.FlatReserveWidth

/-! The least possible cursor width is attained by the machine run,
including the reservation and the initial writes into dirty memory. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {A k m c : ℕ} {b : Bank}

def launch (A k m c : ℕ) (b : Bank) (ops : List Op) : (Bool × Bank) × ℕ × ℕ :=
  let t := prepare A k m c b
  match t.1.1 with
  | none => ((false,b),0,t.2.2)
  | some _ =>
    let u := play k m c t.1.2 ops
    (u.1,t.2.1+u.2,t.2.2)

theorem launch_spec (hb : b.size+1 = 2^A) (hs : stop k m c < 2^A) (ops : List Op) :
    let t := launch A k m c b ops
    let a := (boot m c).1
    (t.1.1 = true ↔ accepts a ops) ∧ Changed k b t.1.2 (run a ops) ∧
      t.2 = (m*cursorWidth c+c+probes a ops,reserveFee A k m c+(m*cursorWidth c+c)*A) := by
  obtain ⟨hr,h,e,hf⟩ := init_spec hb hs
  obtain ⟨ha,hp,g⟩ := h.play_spec ops
  simp only [launch,prepare_eq,hr,hf,hp]
  exact ⟨ha,⟨g.image,e.trans g.frame⟩,trivial⟩

theorem launch_iff (hb : b.size+1 = 2^A) (k m c : ℕ) (ops : List Op) :
    (launch A k m c b ops).1.1 = true ↔
      (reserve A k m c).1 ≠ none ∧ accepts (boot m c).1 ops := by
  by_cases hs : stop k m c < 2^A
  · have hr : (reserve A k m c).1 ≠ none := by
      unfold stop base at hs
      rw [reserve_eq,ite_eq_left hs]
      exact fun h => by cases h
    rw [and_iff_right hr]
    exact (launch_spec hb hs ops).1
  · have he := init_reject b (le_of_not_gt hs)
    unfold stop base at hs
    simp [launch,prepare_eq,he,reserve_eq,hs]

theorem launch_width (hb : b.size+1 = 2^A) (k : ℕ) (ops : List Op) :
    (∃ m c, (launch A k m c b ops).1.1 = true) ↔ positive ops ∧ cursorWidth
      (k+(need start ops).1*cursorWidth (need start ops).2+(need start ops).2) ≤ A := by
  simp only [launch_iff hb]
  exact trace_width A k ops

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
