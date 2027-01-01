import MathProofs.DyadicRank.CompactSimulate

/-! Two independent maxima exactly characterize admission. A put
must have a positive width. Releases have no precondition. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
variable {m c : ℕ} {a : Pool m c} {b : Demand}

def need (b : Demand) : List Op → ℕ × ℕ
  | [] => (0,0)
  | .put w x :: ops =>
    let z := need (b.next (.put w x)) ops
    (max (b.gap+1) z.1,max (b.used+w) z.2)
  | .drop i :: ops => need (b.next (.drop i)) ops

def positive : List Op → Prop
  | [] => True
  | .put w _ :: ops => 0 < w ∧ positive ops
  | .drop _ :: ops => positive ops

def accepts (a : Pool m c) : List Op → Prop
  | [] => True
  | .put w x :: ops => (a.insert x).1.1 ≠ none ∧ accepts (step a (.put w x)) ops
  | .drop i :: ops => accepts (step a (.drop i)) ops

theorem Matches.capacity (h : Matches a b) (ops : List Op) :
    accepts a ops ↔ positive ops ∧ (need b ops).1 ≤ m ∧ (need b ops).2 ≤ c := by
  induction ops generalizing a b with
  | nil => simp [accepts,positive,need]
  | cons op ops ih =>
    cases op with
    | drop i =>
      simp only [accepts,positive,need]
      exact ih (h.drop i)
    | put w x =>
      have he : (a.insert x).1.1 ≠ none ↔ a.Room w := by
        rw [insert_eq h.fits]
        split
        next hr => exact ⟨fun _ => hr,fun _ => by simp⟩
        next hr => exact ⟨fun hn => (hn rfl).elim,fun hp => (hr hp).elim⟩
      simp only [accepts,he,positive,need,max_le_iff]
      constructor
      · rintro ⟨hr,hs⟩
        obtain ⟨hp,hm,hc⟩ := (ih (h.put hr x)).mp hs
        have hi : b.gap+1 ≤ m := by rw [h.gap]; exact hr.2.1
        have hu : b.used+w ≤ c := by rw [h.size]; exact hr.2.2
        exact ⟨⟨hr.1,hp⟩,⟨hi,hm⟩,hu,hc⟩
      · rintro ⟨⟨hw,hp⟩,⟨hi,hm⟩,hu,hc⟩
        rw [h.gap] at hi
        rw [h.size] at hu
        have hr : a.Room w := ⟨hw,hi,hu⟩
        exact ⟨hr,(ih (h.put hr x)).mpr ⟨hp,hm,hc⟩⟩

theorem capacity_iff (m c : ℕ) (ops : List Op) :
    accepts (boot m c).1 ops ↔ positive ops ∧ (need start ops).1 ≤ m ∧ (need start ops).2 ≤ c :=
  (initial m c).capacity ops

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
