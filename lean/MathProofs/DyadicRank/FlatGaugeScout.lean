import MathProofs.DyadicRank.FlatGaugeMeasure

/-! Increment on the outward trip. The first failed carry turns
the main head around at the current cell. This need never visit
the physical end if the counter tape is short. -/
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge

def scout (a : List Unit) : List Unit → List Bool → Option (List Bool) × ℕ
  | [], xs => (some xs,1)
  | _ :: s, xs =>
    let r := turn a xs
    match r.1 with
    | none => (none,r.2+1)
    | some ys =>
      let t := scout a s ys
      (t.1,t.2+r.2+3)

/-- The main tape is homogeneous up to the marker. -/
theorem move_blank (u : Unit) (s p : List Unit) : s ++ (u :: p) = (u :: s) ++ p := by
  induction s with
  | nil => rfl
  | cons v s ih =>
    have hv : v = u := Subsingleton.elim _ _
    subst v
    exact congrArg (List.cons u) ih

/-- The accumulator contains the code for the cells already passed.
The fee identity cancels the marker counted in both sweeps. -/
theorem scout_ok (a s p : List Unit) (h : s.length+p.length < 2^a.length) :
    (scout a s (sweep p).1).1 = some (sweep (s ++ p)).1 ∧
      (scout a s (sweep p).1).2 + (sweep p).2 = (sweep (s ++ p)).2 + 1 := by
  induction s generalizing p with
  | nil => exact ⟨rfl,Nat.add_comm _ _⟩
  | cons u s ih =>
    rw [List.length_cons] at h
    have ht : (u::p).length < 2^a.length := by rw [List.length_cons]; omega
    have hl := (fits_iff a (u::p)).mpr ht
    have he := turn_ok a (sweep p).1 hl
    obtain ⟨hv,hc⟩ := ih (u::p) (by rw [List.length_cons]; omega)
    rw [move_blank] at hv hc
    change (scout a s (ripple (sweep p).1).1).2 +
      ((sweep p).2+(ripple (sweep p).1).2+3) = (sweep ((u::s) ++ p)).2 + 1 at hc
    simp only [scout,he]
    exact ⟨hv,by omega⟩

theorem scout_full (a s p : List Unit) (hp : p.length < 2^a.length)
    (h : 2^a.length ≤ s.length+p.length) :
    (scout a s (sweep p).1).1 = none ∧
      (scout a s (sweep p).1).2 + (sweep p).2 + a.length = 9*(2^a.length-1)+3 := by
  induction s generalizing p with
  | nil => simp only [List.length_nil] at h; omega
  | cons u s ih =>
    rw [List.length_cons] at h
    by_cases ht : (u::p).length < 2^a.length
    · have hl := (fits_iff a (u::p)).mpr ht
      have he := turn_ok a (sweep p).1 hl
      obtain ⟨hv,hc⟩ := ih (u::p) ht (by rw [List.length_cons]; omega)
      dsimp only [sweep] at hv hc
      simp only [scout,he]
      exact ⟨hv,by omega⟩
    · have hl := (fits_iff a p).mpr hp
      have hn := mt (fits_iff a (u::p)).mp ht
      obtain ⟨he,hz⟩ := turn_full a (sweep p).1 hl (Nat.lt_of_not_ge hn)
      have hc := (sweep_eq p).2.2
      rw [hz] at hc
      rw [List.length_cons] at ht
      simp only [scout,he]
      exact ⟨trivial,by omega⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge
