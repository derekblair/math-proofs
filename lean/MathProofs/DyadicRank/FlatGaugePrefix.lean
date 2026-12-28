import MathProofs.DyadicRank.FlatGaugeEarly

/-! If incrementing a full counter fails, the main head has already
passed every cell addressable by that port. Select the all-zero bias
on this branch. The controller need not learn the remaining length. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge
open Cache.Slots.Deferred (cursorWidth)

def usable (a s : List Unit) := min s.length (2^a.length-1)

theorem usable_iff (a s : List Unit) (x : ℕ) :
    x ≤ usable a s ↔ x ≤ s.length ∧ cursorWidth x ≤ a.length := by
  have hp : 0 < 2^a.length := by positivity
  unfold usable
  constructor
  · intro h
    have hx := h.trans (min_le_left _ _)
    have ht := h.trans (min_le_right _ _)
    have hl : x+1 ≤ 2^a.length := by omega
    exact ⟨hx,Nat.clog_le_of_le_pow hl⟩
  · rintro ⟨hx,ht⟩
    have hl := (Packed.vertex_fit x).trans_le (Nat.pow_le_pow_right (by decide) ht)
    exact le_min hx (by omega)

theorem full_port (d : ℕ) :
    cursorWidth (2^d-1) = d ∧ bias d (2^d-1) = 0 := by
  have hp : 0 < 2^d := by positivity
  have hs : 2^d-1+1 ≤ 2^d := by omega
  refine ⟨Nat.le_antisymm (Nat.clog_le_of_le_pow hs) ?_,by unfold bias; omega⟩
  by_contra h
  have hl : cursorWidth (2^d-1) + 1 ≤ d := by omega
  have hu := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  rw [pow_succ] at hu
  have hv := Packed.vertex_fit (2^d-1)
  omega

def runPrefix (a s : List Unit) (prior : ℕ) (ops : List Op) : (Bool × Deck) × ℕ :=
  let t := scout a s []
  let r :=
    match t.1 with
    | none => biasedRun a.length 0 blank ops
    | some xs => biasedRun xs.length (code xs) blank ops
  (r.1,prior+t.2+r.2)

theorem runPrefix_eq (a s : List Unit) (prior : ℕ) (ops : List Op) :
    runPrefix a s prior ops =
      let r := limited (cursorWidth (usable a s)) (usable a s) ops
      (r.1,prior+(scout a s []).2+r.2) := by
  have he := (scout_eq a s).1
  by_cases ha : s.length < 2^a.length
  · have hl : s.length ≤ 2^a.length-1 := by omega
    obtain ⟨hw,hb,_⟩ := port_eq s
    rw [measure_ok a s ha] at he
    simp only [runPrefix,he,hw,hb,usable,min_eq_left hl,limited]
  · have hf := le_of_not_gt ha
    have hl : 2^a.length-1 ≤ s.length := by omega
    obtain ⟨hw,hb⟩ := full_port a.length
    rw [(measure_full a s hf).1] at he
    simp only [runPrefix,he,usable,min_eq_right hl,limited,hw,hb]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge
