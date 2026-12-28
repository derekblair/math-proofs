import MathProofs.DyadicRank.PageLocal
import MathProofs.DyadicRank.PageStack

/-! The outer address is a page number. All indices inside a page
still use the original ports. The same page contains the ticket,
the two occupancy arrays and the two payload arrays. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
variable {n m : ℕ} {i j : Fin m} {a : Heap n} {xs : List (Fin m)}

structure Pages (n m : ℕ) where
  banks : Array (Heap n)
  stack : FreeStack m

def Pages.atPage (s : Pages n m) (i : Fin m) :=
  s.banks[i.val]?.getD ⟨⟨#[],#[]⟩,#[],#[],#[]⟩

def Pages.edit (s : Pages n m) (i : Fin m) (a : Heap n) (u : FreeStack m) : Pages n m :=
  ⟨s.banks.setIfInBounds i.val a,u⟩

structure Inventory (s : Pages n m) (xs : List (Fin m)) : Prop where
  size : s.banks.size = m
  stack : Suffix s.stack xs
  distinct : xs.Nodup
  pages : ∀ i, PageReady (s.atPage i)
  free : ∀ i, slot (s.atPage i) 0 = none ↔ i ∈ xs

def Sound (s : Pages n m) := ∃ xs, Inventory s xs

variable {s : Pages n m}

theorem Inventory.here (h : Inventory s xs) (i : Fin m) (a : Heap n) (u : FreeStack m) :
    (s.edit i a u).atPage i = a := by
  have hi := i.isLt.trans_eq h.size.symm
  simp [Pages.edit,Pages.atPage,Array.getElem?_setIfInBounds,hi]

theorem Inventory.away (h : Inventory s xs) (ne : j ≠ i) (a : Heap n) (u : FreeStack m) :
    (s.edit i a u).atPage j = s.atPage j := by
  have hi := i.isLt.trans_eq h.size.symm
  have hn : j.val ≠ i.val := fun e => ne (Fin.ext e)
  simp only [Pages.edit,Pages.atPage,Array.getElem?_setIfInBounds,ite_eq_left hi]
  split_ifs <;> first | rfl | omega

theorem Inventory.edit (h : Inventory s xs) {ys : List (Fin m)} {u : FreeStack m}
    (hu : Suffix u ys) (hd : ys.Nodup) (ha : PageReady a)
    (hi : slot a 0 = none ↔ i ∈ ys) (ho : ∀ j, j ≠ i → (j ∈ xs ↔ j ∈ ys)) :
    Inventory (s.edit i a u) ys := by
  refine ⟨by simp [Pages.edit,h.size],hu,hd,?_,?_⟩
  · intro j
    by_cases e : j = i
    · subst j
      rw [h.here]
      exact ha
    rw [h.away e]
    exact h.pages j
  · intro j
    by_cases e : j = i
    · subst j
      rw [h.here]
      exact hi
    rw [h.away e]
    exact (h.free j).trans (ho j e)

theorem Inventory.room (h : Inventory s xs) (hi : i ∉ xs) : 0 < s.stack.top := by
  have hd := List.nodup_cons.mpr ⟨hi,h.distinct⟩
  have hl := Finset.card_le_univ (i :: xs).toFinset
  rw [List.toFinset_card_of_nodup hd,List.length_cons,Fintype.card_fin] at hl
  have he := h.stack.endAt
  omega

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
