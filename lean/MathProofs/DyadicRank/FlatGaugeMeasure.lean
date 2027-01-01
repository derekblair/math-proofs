import MathProofs.DyadicRank.FlatGaugeLimit

/-! A failed ripple disables the remaining turns. The main head
still finishes its return to the origin. With a counter of width
a, the first failure occurs at increment 2^a. -/
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge

def measure (a : List Unit) : List Unit → Option (List Bool) × ℕ
  | [] => (some [],1)
  | _ :: s =>
    let t := measure a s
    match t.1 with
    | none => (none,t.2+3)
    | some xs =>
      let u := turn a xs
      (u.1,t.2+u.2+3)

theorem fits_iff (a s : List Unit) : (sweep s).1.length ≤ a.length ↔ s.length < 2^a.length := by
  rw [(port_eq s).1]
  exact ⟨fun h => (Packed.vertex_fit s.length).trans_le (Nat.pow_le_pow_right (by decide) h),
    fun h => Nat.clog_le_of_le_pow h⟩

theorem measure_ok (a s : List Unit) (h : s.length < 2^a.length) :
    measure a s = (some (sweep s).1,(sweep s).2) := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    have hl := (fits_iff a (u::s)).mpr h
    have hs := ih (Nat.lt_trans (Nat.lt_succ_self s.length) h)
    have he := turn_ok a (sweep s).1 hl
    simp only [measure,hs,he,sweep]

theorem measure_full (a s : List Unit) (h : 2^a.length ≤ s.length) :
    (measure a s).1 = none ∧
      (measure a s).2 + a.length = 3*s.length+6*(2^a.length-1)+2 := by
  induction s with
  | nil =>
    have hp : 0 < 2^a.length := by positivity
    exact (Nat.not_le_of_lt hp h).elim
  | cons u s ih =>
    by_cases ht : 2^a.length ≤ s.length
    · obtain ⟨hf,hc⟩ := ih ht
      simp only [measure,hf,List.length_cons]
      exact ⟨trivial,by omega⟩
    · have hs := Nat.lt_of_not_ge ht
      have hl := (fits_iff a s).mpr hs
      have hn := mt (fits_iff a (u::s)).mp (Nat.not_lt_of_ge h)
      obtain ⟨he,hz⟩ := turn_full a (sweep s).1 hl (Nat.lt_of_not_ge hn)
      have hc := (sweep_eq s).2.2
      rw [hz] at hc
      rw [List.length_cons] at h
      simp only [measure,measure_ok a s hs,he,List.length_cons]
      exact ⟨trivial,by omega⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge
