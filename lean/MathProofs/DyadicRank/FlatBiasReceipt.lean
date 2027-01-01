import MathProofs.DyadicRank.FlatBiasFirst
import MathProofs.DyadicRank.FlatCappedRead

/-! The checkout theorem uses only the receipt. It therefore also
applies between two successive power-of-two port sizes. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word)
open Cache.Slots.Deferred (cursorWidth)
variable {A B w : ℕ} {ops : List Op}

theorem limited_word (ha : B < 2^A) (hw : 0 < w) (x : Word w) (hs : cursorWidth w+w ≤ B)
    (ho : positive ops) (hi : Op.drop 0 ∉ ops) :
    ∃ front rest, ops = front ++ rest ∧ Receipt A B (.put w x :: front) rest
      (limited A B (.put w x :: ops)) x := by
  obtain ⟨front,rest,he,hb,hn⟩ := admitted_split hw x hs ho
  subst ops
  obtain ⟨hf,hr⟩ := positive_parts ho
  have hh : positive (.put w x :: front) := ⟨hw,hf⟩
  have hj : Op.drop 0 ∉ front := fun h => hi (List.mem_append.mpr (Or.inl h))
  have hl := (from_zero hh).1
  obtain ⟨_,hm,hd,_⟩ := history #[] hh
  obtain ⟨q,g,f,hx⟩ := first_word #[] hw x hf hj
  refine ⟨front,rest,rfl,?_⟩
  rw [limited,← List.cons_append,biased_exact ha (positive_join hh hr) hb hn]
  refine ⟨hb,hn,ranAll_iff rest,hl,Nat.add_le_add (exactFee_bound hh A rest) ?_,⟨q,g,f,hx⟩⟩
  change price (drive (beginAt #[]) (.put w x :: front)).1.data.size *
    headContacts (drive (beginAt #[]) (.put w x :: front)).1.slots
      (drive (beginAt #[]) (.put w x :: front)).1.bits w ≤ _
  exact le_of_eq (by rw [hl,hm,hd])

theorem limited_checkout (ha : B < 2^A) (hw : 0 < w) (x : Word w)
    (ho : positive ops) (hi : Op.drop 0 ∉ ops) :
    let d := (limited A B (.put w x :: ops)).1.2
    (checkout d.slots d.bits d.tape 0 w).1.1 = some x ↔ cursorWidth w+w ≤ B := by
  by_cases hs : cursorWidth w+w ≤ B
  · obtain ⟨_,_,_,h⟩ := limited_word ha hw x hs ho hi
    exact iff_of_true h.release_first.1 hs
  · rw [limited_refused ha x ops (Nat.lt_of_not_ge hs)]
    exact iff_of_false (show none ≠ some x from fun h => by cases h) hs

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
