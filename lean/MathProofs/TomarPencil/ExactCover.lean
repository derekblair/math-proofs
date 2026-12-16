import MathProofs.TomarPencil.Encoding

/-! An exact-cover search with arbitrary pivot selection and bit masks attached
to the rows. Only exhaustiveness in the direction needed for exclusion is used. -/
namespace TomarPencil.ExactCover
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

abbrev Pivot (α : Type*) := (s : Finset α) → s.Nonempty → {a // a ∈ s}

def solve (pool : Finset (Finset α)) (mask : Finset α → ℕ) (next : Pivot α) :
    ℕ → Finset α → Finset ℕ
  | 0, S => if S = ∅ then {0} else ∅
  | n+1, S =>
    if h : S.Nonempty then
      (pool.filter fun R => (next S h).val ∈ R ∧ R ⊆ S).biUnion fun R =>
        (solve pool mask next n (S \ R)).image fun m => mask R ||| m
    else {0}

/-- Pick a witness from the given partition at the selected uncovered object.
Deleting its entire row preserves exact coverage on the remaining objects. -/
theorem exhaustive (pool : Finset (Finset α)) (mask : Finset α → ℕ) (next : Pivot α)
    (row : β → Finset α) (supported : ℕ → Prop) {n : ℕ} {S : Finset α} {T : Finset β}
    (size : T.card ≤ n)
    (ok : ∀ x ∈ T, row x ∈ pool ∧ row x ⊆ S ∧
      ∀ k, (mask (row x)).testBit k = true → supported k)
    (part : ∀ a ∈ S, ∃! x, x ∈ T ∧ a ∈ row x) :
    ∃ m ∈ solve pool mask next n S, ∀ k, m.testBit k = true → supported k := by
  induction n generalizing S T with
  | zero =>
    have e : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨x,⟨hx,_⟩,_⟩ := part a ha
      exact (Nat.not_le.mpr (card_pos.mpr ⟨x,hx⟩)) size
    exact ⟨0,by simp [solve,e],by simp⟩
  | succ n ih =>
    rw [solve]
    split
    · rename_i h
      obtain ⟨x,⟨hx,a⟩,_⟩ := part _ (next S h).property
      have s : (T.erase x).card ≤ n := by rw [card_erase_of_mem hx]; omega
      obtain ⟨m,hm,u⟩ := ih (S := S \ row x) s (by
        intro y hy
        obtain ⟨ne,hy⟩ := mem_erase.mp hy
        obtain ⟨t,k,v⟩ := ok y hy
        exact ⟨t,fun z hz => mem_sdiff.mpr ⟨k hz,fun e =>
          ne ((part z (k hz)).unique ⟨hy,hz⟩ ⟨hx,e⟩)⟩,v⟩) (by
        intro z hz
        obtain ⟨b,c⟩ := mem_sdiff.mp hz
        obtain ⟨y,⟨hy,dy⟩,v⟩ := part _ b
        have ne : y ≠ x := by rintro rfl; contradiction
        exact ⟨y,⟨mem_erase.mpr ⟨ne,hy⟩,dy⟩,fun w t => v w ⟨(mem_erase.mp t.1).2,t.2⟩⟩)
      obtain ⟨t,k,v⟩ := ok x hx
      refine ⟨mask (row x) ||| m,mem_biUnion.mpr ⟨row x,mem_filter.mpr ⟨t,a,k⟩,
        mem_image.mpr ⟨m,hm,rfl⟩⟩,?_⟩
      intro j hj
      rw [Nat.testBit_or,Bool.or_eq_true] at hj
      exact hj.elim (v j) (u j)
    exact ⟨0,by simp,by simp⟩

end TomarPencil.ExactCover
