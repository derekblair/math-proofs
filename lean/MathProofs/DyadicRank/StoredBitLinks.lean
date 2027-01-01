import MathProofs.DyadicRank.StoredBitEmit

/-! The stored predecessor chain traverses exactly the emitted records,
even with unrelated allocations between consecutive operations. -/
namespace DyadicRank.StoredBit.Heap
open StoredUniform
variable {K : Type}

def Links (read : ℕ → Header K) : Option ℕ → List (Record K) → Prop
  | j, [] => j = none
  | j, r :: rs => j = some r.dst ∧
    ∃ prev, read r.dst = ⟨prev, r.x, r.y, r.coeff⟩ ∧ Links read prev rs

theorem keep_links {t : ℕ → Header K} {j : Option ℕ} {rs : List (Record K)}
    (h : Links t j rs) {k : ℕ} (hk : ∀ r ∈ rs, r.dst < k) (w : Header K) :
    Links (Function.update t k w) j rs := by
  induction rs generalizing j with
  | nil => exact h
  | cons r rs ih =>
    rw [Links] at h ⊢
    obtain ⟨hj, prev, he, hp⟩ := h
    exact ⟨hj, prev, (Function.update_of_ne (hk r List.mem_cons_self).ne _ _).trans he,
      ih hp (fun a ha => hk a (List.mem_cons_of_mem _ ha))⟩

variable [CommRing K]

theorem record_lt (base : ℕ) (v : ℕ → K) (as : List (Op K)) :
    ∀ r ∈ records base v as, r.dst < (emit base v as).cursor := by
  induction as with
  | nil => simp [records]
  | cons a as ih =>
    intro r hr
    rw [records, List.mem_cons] at hr
    simp only [emit, push, dest]
    rcases hr with rfl | hr
    · simp [record, dest]
    · have := ih r hr
      omega

theorem emit_links (base : ℕ) (v : ℕ → K) (as : List (Op K)) :
    Links (emit base v as).read (emit base v as).top (records base v as) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have hk : ∀ r ∈ records base v as, r.dst < dest a (emit base v as) := by
      intro r hr
      have := record_lt base v as r hr
      unfold dest
      omega
    rw [records, Links]
    exact ⟨rfl, (emit base v as).top, Function.update_self _ _ _, keep_links ih hk _⟩

theorem record_count (base : ℕ) (v : ℕ → K) (as : List (Op K)) :
    (records base v as).length = as.length := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [records, List.length_cons, List.length_cons, ih]

end DyadicRank.StoredBit.Heap
