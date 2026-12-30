import MathProofs.DyadicRank.FlatCappedFirst

/-! Bound the final two surveys by the live directory dimensions.
Only the guard can refer to an additional handle. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Online (State)
open Cache.Slots.Deferred (cursorWidth)
variable {A B : ℕ} {v : State} {t : Demand}

theorem scans_live (h : Valid v t) :
    scans (view v) ≤ price v.data.size*(2*(v.slots*cursorWidth v.bits)) := by
  obtain ⟨m,c,b⟩ := v
  obtain ⟨a,f,g⟩ := h
  have hc := add_cost (vacancy_spec c b m 0).2 (total_spec c b m).2
  have he : (findGap 0 c b m 0).2 + (tally 0 c b m).2 = a.scanCost :=
    congrArg Plan.probes (survey_eq f g 0)
  rw [he] at hc
  exact hc.trans (Nat.mul_le_mul_left _ (scan_le a))

def rejectPrice (A F m c : ℕ) :=
  price F*(2*(m*cursorWidth c)) + reserveFee A 0 (m+1) 0

theorem preflight_refused (h : Valid v t) (hb : v.data.size ≤ B) (ha : B+1 = 2^A)
    (op : Op) (hf : (preflight A (view v) op).1.1 = false) :
    let u := preflight A (view v) op
    u.1.2 = view v ∧ u.2 ≤ rejectPrice A v.data.size v.slots v.bits := by
  by_cases hz : span (edit v op).1.2 ≤ B
  · rw [preflight_eq h hb ha,ite_eq_left hz] at hf
    cases hf
  · simp only [preflight_eq h hb ha,ite_eq_right hz]
    exact ⟨trivial,Nat.add_le_add (scans_live h) (guarded_columns h op A _ le_rfl)⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
