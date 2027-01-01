import MathProofs.DyadicRank.FlatGaugeCounter

/-! An initially blank finite tape is a run of unit symbols up to
a distinguishable turnaround. The main head does no writes. On the
return trip the counter head makes one excursion for each usable cell.
The blank suffix of that second tape is assumed available. -/
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge
open Cache.Slots.Deferred (cursorWidth)

def sweep : List Unit → List Bool × ℕ
  | [] => ([],1)
  | _ :: s =>
    let x := sweep s
    let y := ripple x.1
    (y.1,x.2+y.2+3)

theorem sweep_eq (s : List Unit) :
    amount (sweep s).1 = s.length ∧ Short (sweep s).1 ∧
      (sweep s).2 + 4*zeros (sweep s).1 = 9*s.length + 1 := by
  induction s with
  | nil => exact ⟨rfl,(by decide : 2^0 ≤ 2*0+1),rfl⟩
  | cons u s ih =>
    obtain ⟨he,hs,hp⟩ := ih
    obtain ⟨hv,hc⟩ := ripple_eq (sweep s).1
    have hu := ripple_short hs
    simp only [sweep,List.length_cons,Short]
    exact ⟨hv.trans (congrArg Nat.succ he),by omega,by omega⟩

theorem port_eq (s : List Unit) :
    (sweep s).1.length = cursorWidth s.length ∧
      code (sweep s).1 = bias (cursorWidth s.length) s.length ∧
      (sweep s).2 ≤ 9*s.length+1 := by
  obtain ⟨he,hs,hp⟩ := sweep_eq s
  have hl := hs.width
  rw [he] at hl
  have hc := complement (sweep s).1
  rw [he,hl] at hc
  unfold bias
  exact ⟨hl,by omega,by omega⟩

theorem guard_eq (s : List Unit) (m c : ℕ) :
    let xs := (sweep s).1
    let r := reserve xs.length (code xs) m c
    (r.1 ≠ none ↔ stop 0 m c ≤ s.length) ∧
      r.2 = reserveFee (cursorWidth s.length) 0 m c := by
  obtain ⟨hl,hb,_⟩ := port_eq s
  dsimp only
  rw [hl,hb]
  obtain ⟨he,hf⟩ := biased_guard (bias_eq (Packed.vertex_fit s.length)) m c
  rw [reserve_eq _ 0 m c] at hf
  exact ⟨he,hf⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge
