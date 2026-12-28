import MathProofs.DyadicRank.FlatRelocateCells
import MathProofs.DyadicRank.FlatRelocateBits

/-! Equality of all guarded reads, including the new handle range
and requests for an incorrect width. The first vacancy also survives. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Slab (Bank)
variable {m c s d : ℕ} {a : Pool m c} {q : Pool s d}

theorem Retabled.withData (e : Retabled a q m) (v : Bank) :
    Retabled a (⟨q.table,v⟩ : Pool s d) m := by
  have hp (j : ℕ) : (⟨q.table,v⟩ : Pool s d).pos j = q.pos j := by
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg (· + q.len j) ih
  exact ⟨(hp s).trans e.total,e.old,e.free⟩

theorem Retabled.read_eq (e : Retabled a q m) (hm : m ≤ s)
    (hp : ∀ j < a.pos m, q.data[j]? = a.data[j]?) (i w : ℕ) :
    q.read i w = a.read i w := by
  have he : i < s ∧ 0 < w ∧ q.len i = w ↔ i < m ∧ 0 < w ∧ a.len i = w := by
    constructor
    · rintro ⟨hi,hw,hl⟩
      have hj : i < m := by
        by_contra hn
        have hz := e.free i hi (le_of_not_gt hn)
        omega
      exact ⟨hj,hw,(e.old i hj).symm.trans hl⟩
    · rintro ⟨hi,hw,hl⟩
      exact ⟨hi.trans_le hm,hw,(e.old i hi).trans hl⟩
  simp only [Pool.read,he]
  split
  · next ht =>
    rw [e.offset i ht.1.le]
    exact congrArg some (prefix_load hp w (a.pos i) (by rw [← ht.2.2]; exact pos_sep a ht.1))
  · rfl

theorem Retabled.gap_eq (e : Retabled a q m) (hm : m ≤ s) : q.gap = a.gap := by
  obtain ⟨ha,ha0,ha1,_⟩ := gap_spec a
  obtain ⟨_,hq0,hq1,_⟩ := gap_spec q
  apply Nat.le_antisymm
  · by_contra hn
    have hg := lt_of_not_ge hn
    have hs := hg.trans_le (gap_spec q).1
    apply hq1 _ hg
    rcases Nat.eq_or_lt_of_le ha with he | ht
    · exact e.free _ hs he.ge
    · exact (e.old _ ht).trans (ha0 ht)
  · by_contra hn
    have hg := lt_of_not_ge hn
    have ht := hg.trans_le ha
    exact ha1 _ hg ((e.old _ ht).symm.trans (hq0 (ht.trans_le hm)))

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
