import MathProofs.DyadicRank.PageImage
import MathProofs.DyadicRank.PageTrace

/-! Back the array of heaps by an array of fixed-width words.
A transaction reads one word and writes at most one word. The
decoded state is a specification and is never stored alongside it. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
variable {n m : ℕ} {i : Fin m} {s : Pages n m} {a : Heap n} {u : FreeStack m}

structure PageStore (n m : ℕ) where
  words : Array (Word (pageWidth n))
  ids : Array (Fin m)
  cursor : Word (cursorWidth m)

def PageStore.stack (r : PageStore n m) : FreeStack m := ⟨r.ids,r.cursor.val⟩

def PageStore.read (r : PageStore n m) (i : Fin m) :=
  decodePage n (r.words[i.val]?.getD (narrow _ 0))

def PageStore.put (r : PageStore n m) (i : Fin m) (a : Heap n) (u : FreeStack m) :
    PageStore n m :=
  ⟨r.words.setIfInBounds i.val (encodePage a),u.cells,narrow _ u.top⟩

structure Backed (r : PageStore n m) (s : Pages n m) : Prop where
  sound : Sound s
  size : r.words.size = m
  stack : r.stack = s.stack
  read : ∀ i, r.read i = s.atPage i

variable {r : PageStore n m}

theorem Sound.top (h : Sound s) : s.stack.top < 2^cursorWidth m := by
  obtain ⟨xs,hx⟩ := h
  exact ((Nat.le_add_right _ _).trans_eq hx.stack.endAt).trans_lt (Packed.vertex_fit m)

theorem Backed.put (h : Backed r s) (hs : Sound (s.edit i a u)) :
    Backed (r.put i a u) (s.edit i a u) := by
  have hu : u.top < 2^cursorWidth m := hs.top
  obtain ⟨xs,hx⟩ := h.sound
  obtain ⟨ys,hy⟩ := hs
  have ha := hy.pages i
  rw [hx.here] at ha
  have hi := i.isLt.trans_eq h.size.symm
  refine ⟨⟨ys,hy⟩,by simp [PageStore.put,h.size],?_,?_⟩
  · change FreeStack.mk u.cells (narrow (cursorWidth m) u.top).val = u
    rw [narrow_ok _ _ hu]
  · intro j
    by_cases e : j = i
    · subst j
      rw [hx.here]
      simp [PageStore.read,PageStore.put,Array.getElem?_setIfInBounds,hi,decodePage_encode ha]
    · rw [hx.away e,← h.read j]
      have hn : j.val ≠ i.val := fun he => e (Fin.ext he)
      simp only [PageStore.read,PageStore.put,Array.getElem?_setIfInBounds,ite_eq_left hi]
      split_ifs <;> first | rfl | omega

def PageStore.bits (r : PageStore n m) :=
  r.words.size * pageWidth n + r.ids.size * cursorWidth m + cursorWidth m

theorem Backed.bits (h : Backed r s) :
    r.bits = m * (pageBits n + cursorWidth m) + cursorWidth m := by
  obtain ⟨xs,hx⟩ := h.sound
  have hi : r.ids.size = m := by
    change r.stack.cells.size = m
    rw [h.stack,hx.stack.size]
  rw [PageStore.bits,h.size,hi,pageWidth_eq,Nat.mul_add]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
