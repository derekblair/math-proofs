import MathProofs.DyadicRank.BitmapSearch

/-! Bound the distance scanned by the number of occupied cells
at entry. This is a specification count. The search never computes
a cardinality or enumerates the candidate blocks. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Arena (Word)
variable {D : ℕ} {a : Array Bool} {k : ℕ}

def used (a : Array Bool) := (Finset.range a.size).filter fun j => a[j]? = some true

private theorem obstacle {b : ℕ} (hb : b+k ≤ a.size) (h : ¬ Hole a k b) :
    ∃ j : ↥(used a), b ≤ j.val ∧ j.val < b+k := by
  by_contra hn
  apply h
  refine ⟨hb,?_⟩
  intro j hl hr
  have hj := hr.trans_le hb
  rw [Array.getElem?_eq_getElem hj]
  cases he : a[j] with
  | false => rfl
  | true =>
    have hu : j ∈ used a := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hj,by rw [Array.getElem?_eq_getElem hj,he]⟩
    exact (hn ⟨⟨j,hu⟩,hl,hr⟩).elim

/-- Among the first s+1 disjoint blocks of length k, one is free
if there are s occupied positions. This also covers k = 0. -/
theorem block (h : ((used a).card+1)*k ≤ a.size) :
    ∃ b, Hole a k b ∧ b ≤ (used a).card*k := by
  let s := (used a).card
  by_contra hn
  have hit : ∀ i : Fin (s+1), ∃ j : ↥(used a), i.val*k ≤ j.val ∧ j.val < (i.val+1)*k := by
    intro i
    have he := (Nat.mul_le_mul_right k (Nat.succ_le_of_lt i.isLt)).trans h
    have hu : i.val*k ≤ s*k := Nat.mul_le_mul_right k (Nat.le_of_lt_succ i.isLt)
    rw [Nat.succ_mul] at he ⊢
    exact obstacle he (fun hx => hn ⟨_,hx,hu⟩)
  choose f hf using hit
  have sep : ∀ i j : Fin (s+1), i.val < j.val → (f i).val < (f j).val := by
    intro i j hij
    exact (hf i).2.trans_le ((Nat.mul_le_mul_right k (Nat.succ_le_of_lt hij)).trans (hf j).1)
  have hinj : Function.Injective f := by
    intro i j he
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hl | hl | hl
    · exact ((sep i j hl).ne (congrArg Subtype.val he)).elim
    · exact hl
    · exact ((sep j i hl).ne (congrArg Subtype.val he.symm)).elim
  have bad := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin,Fintype.card_coe] at bad
  exact (Nat.not_succ_le_self s) bad

def reach (a : Array Bool) (k : ℕ) := min a.size (((used a).card+1)*k)

theorem search_reads (a : Array Bool) (k : Word D) (ha : a.size < 2^D) :
    (search a k).reads ≤ reach a k.val := by
  have r := search_spec a k ha
  have hu := r.bound
  rw [zero_add] at hu
  refine le_min hu ?_
  by_cases h : ((used a).card+1)*k.val ≤ a.size
  · obtain ⟨b,hb,hl⟩ := block h
    obtain ⟨ok,hs⟩ := r.least b hb
    have he := (r.hit ok).2
    rw [zero_add] at he
    rw [he,Nat.succ_mul]
    exact Nat.add_le_add_right (hs.trans hl) _
  exact hu.trans (by omega)

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
