import MathProofs.PolyspacePoset.Bumps

/-! Tabulate each backward pass over the suffix states before the next one.
Each new token has one terminal slot. Of the internal slots, exactly b
destroy a bump. The states for a given length fit in a polynomial grid. -/

namespace PolyspacePoset

open Finset

variable {α β : Type*}

/-- Store the values eagerly as a finite bag of key/value pairs. -/
def cache (S : Finset β) (f : β → ℕ) : Multiset (β × ℕ) := S.val.map fun x => (x,f x)

def lookup [DecidableEq β] (t : Multiset (β × ℕ)) (x : β) : ℕ :=
  (t.map fun p => if p.1 = x then p.2 else 0).sum

theorem cache_hit [DecidableEq β] {S : Finset β} {x : β} (h : x ∈ S) (f : β → ℕ) :
    lookup (cache S f) x = f x := by
  unfold lookup cache
  rw [Multiset.map_map]
  change ∑ y ∈ S, (if y = x then f y else 0) = _
  simp [h]

variable [DecidableEq α]

/-- Pull the scoring function back along j insertions. Each layer is
materialized once, so the three cases in afterPut do not branch recursively. -/
def pull (R : Finset α) (m : ℕ) : ℕ → (Key α → ℕ) → Key α → ℕ
  | 0, g => g
  | j+1, g =>
    let t := cache (keys R (m+j)) (afterPut (m+j) g)
    pull R m j (lookup t)

variable [PartialOrder α] [DecidableLT α]
variable {R B T : Finset α} {x : α}

theorem tails_score_step (hf : Free R B (insert x T)) (hx : x ∉ T)
    (r : ℕ) (g : Key α → ℕ) :
    ∑ s ∈ tails R B r (insert x T), g (summary R s) =
      ∑ s ∈ tails R B r T, lookup (cache (keys R (R.card+r+T.card))
        (afterPut (R.card+r+T.card) g)) (summary R s) := by
  let m := R.card+r+T.card
  have len {w : List α} (h : TailRow R B r T w) : w.length = m :=
    h.row.size.trans (Nat.add_assoc ..).symm
  trans ∑ v ∈ (tails R B r T) ×ˢ range m, g (summary R (put x v.1 v.2))
  · symm
    apply sum_bij (fun v _ => put x v.1 v.2)
    · intro v h
      exact mem_tails.mpr (put_tail (mem_tails.mp (mem_product.mp h).1) hf hx v.2)
    · rintro ⟨u,i⟩ h ⟨v,j⟩ h' he
      obtain ⟨a,b⟩ := mem_product.mp h
      obtain ⟨c,d⟩ := mem_product.mp h'
      have hu := mem_tails.mp a
      have hv := mem_tails.mp c
      exact Prod.ext_iff.mpr (put_inj (hu.fresh hf hx) (hv.fresh hf hx)
        ((len hu).symm ▸ mem_range.mp b) ((len hv).symm ▸ mem_range.mp d) he)
    · intro w hw
      obtain ⟨u,i,h,hi,e⟩ := remove_tail (mem_tails.mp hw) hf hx
      exact ⟨(u,i),mem_product.mpr ⟨mem_tails.mpr h,mem_range.mpr hi⟩,e⟩
    · intros; rfl
  rw [sum_product]
  refine sum_congr rfl fun s hs => ?_
  have h := mem_tails.mp hs
  have ne : s ≠ [] := by obtain ⟨z,_,t,rfl⟩ := h.first; simp
  obtain ⟨hr,_,free⟩ := hf x (mem_insert_self ..)
  have cmp (y) (hy : y ∈ s) : ¬ x < y ∧ ¬ y < x := by
    exact free y ((h.row.allowed y hy).imp id (fun e =>
      (mem_union.mp e).imp id (fun u => mem_insert_of_mem u)))
  change (∑ i ∈ range m, g (summary R (put x s i))) =
    lookup (cache (keys R m) (afterPut m g)) (summary R s)
  rw [← len h,cache_hit (summary_mem ..),insert_score ne hr cmp]

theorem tails_score (hr : R.Nonempty) (hb : ∀ b ∈ B, ∃ y ∈ R, y < b)
    (hf : Free R B T) (r : ℕ) (g : Key α → ℕ) :
    ∑ s ∈ tails R B r T, g (summary R s) =
      ∑ w ∈ words R B r, pull R (R.card+r) T.card g (summary R w) := by
  induction T using Finset.induction_on generalizing g with
  | empty =>
    have he : tails R B r ∅ = words R B r := by
      ext w
      rw [mem_tails,mem_words]
      exact ⟨fun h => by simpa using h.row,
        fun h => ⟨by simpa using h, first_core hr hb h, by simp⟩⟩
    simp [he,pull]
  | @insert x T hx ih =>
    have sub : Free R B T := by
      intro y hy
      obtain ⟨ny,by',free⟩ := hf y (mem_insert_of_mem hy)
      exact ⟨ny,by',fun z hz =>
        free z (hz.imp id (fun u => u.imp id (fun v => mem_insert_of_mem v)))⟩
    rw [tails_score_step hf hx, ih sub, card_insert_of_notMem hx, pull]

end PolyspacePoset
