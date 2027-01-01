import MathProofs.DyadicRank.StoredQuotSize

/-! Keep every middle image, including a representative of either
endpoint. The eventual injection uses actual vertex IDs. -/
namespace DyadicRank.StoredCover
open Sieve.Pinned.Discovery (Key Buckets Indexed images record read_record record_indexed)
variable {n : ℕ}

def group : List (Key n) → Buckets n
  | [] => ⟨.nil,[]⟩
  | (a,y)::es => record a y (group es)

theorem group_indexed (es : List (Key n)) :
    Indexed (group es) ∧ (group es).touched.length ≤ es.length := by
  induction es with
  | nil => simp [Indexed,group,images]
  | cons t es ih =>
    obtain ⟨a,y⟩ := t
    rw [group,List.length_cons]
    refine ⟨record_indexed a y _ ih.1,?_⟩
    simp only [record]
    split
    · exact Nat.succ_le_succ ih.2
    · exact ih.2.trans (Nat.le_succ _)

theorem mem_group (es : List (Key n)) (a y : Fin n) :
    a ∈ images (group es) y ↔ (a,y) ∈ es := by
  induction es with
  | nil => simp [group,images]
  | cons t es ih =>
    obtain ⟨b,z⟩ := t
    by_cases h : y = z
    · subst z
      simp [group,read_record,ih]
    · simp [group,read_record,h,ih]

theorem group_nodup (es : List (Key n)) (hd : es.Nodup) (y : Fin n) :
    (images (group es) y).Nodup := by
  induction es with
  | nil => simp [group,images]
  | cons t es ih =>
    obtain ⟨a,z⟩ := t
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hd
    rw [group,read_record]
    split
    next hy =>
      subst z
      exact List.nodup_cons.mpr ⟨fun he => ha ((mem_group es a y).mp he),ih ht⟩
    next => exact ih ht

end DyadicRank.StoredCover
