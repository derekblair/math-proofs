import MathProofs.DyadicRank.StoredCoverRank

/-! Counts in the finite fallback are in addition to the
scheduled charges in rank_spec. An admitted input constructs
neither a comparison table nor a candidate. -/
namespace DyadicRank.StoredCover
open Route (Input)
open StoredSynth (tests trials cutoff)
variable {n p U b : ℕ} {N : Input n}

def search (N : Input n) (p U L : ℕ) (qs : List ℕ) : ℕ × ℕ :=
  match select N p U with
  | some _ => (0,0)
  | none => (tests N p L qs,StoredSynth.visits N p L qs)

theorem counts (N : Input n) (p U L : ℕ) (qs : List ℕ) :
    search N p U L qs = if load N ≤ U then (0,0)
      else (tests N p L qs,StoredSynth.visits N p L qs) := by
  simp only [search,select_eq,load,min_le_iff]
  by_cases ha : StoredQuot.count N (StoredQuot.labels N) ≤ U
  · simp [ha]
  · by_cases hb : visits N ≤ U <;> simp [ha,hb]

theorem search_bound (N : Input n) (p U L : ℕ) (qs : List ℕ) (hq : ∀ q ∈ qs, q ≤ 2^b) :
    let s := (2+p)*n
    let T := trials s (cutoff n p L)
    let a := search N p U L qs
    a.1 ≤ qs.length*T ∧ a.2 ≤ qs.length*((T+1)*(2^b)^s) := by
  dsimp only
  rw [counts]
  split
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · exact ⟨StoredSynth.tests_bound N p L qs,StoredSynth.visits_bound N p L qs hq⟩

end DyadicRank.StoredCover
