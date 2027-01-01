import MathProofs.DyadicRank.SlabLayout

/-! Each primitive writes one field. The corresponding update of
the word store appears only in the refinement statements. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
open Arena (narrow)
open Cache.Slots.Deferred (cursorWidth)
variable {n m k : ℕ} {orig a : Bank} {r : PageStore n m}

def setPage (k : ℕ) (a : Bank) (i : Fin m) (x : Heap n) :=
  store (k+i.val*pageWidth n) (encodePage x) a

def setId (n k : ℕ) (a : Bank) (j : ℕ) (i : Fin m) :=
  store (idsAt n m k+j*cursorWidth m) ((indexCode m).write i) a

def setTop (n m k : ℕ) (a : Bank) (j : ℕ) :=
  store (topAt n m k) (narrow (cursorWidth m) j) a

theorem Mirror.setPage (h : Mirror k orig a r) (i : Fin m) (x : Heap n) :
    Mirror k orig (Slab.setPage k a i x)
      { r with words := r.words.setIfInBounds i.val (encodePage x) } := by
  have hm : idsAt n m k ≤ topAt n m k := Nat.le_add_right _ _
  have ht : topAt n m k ≤ stop n m k := Nat.le_add_right _ _
  obtain ⟨e,t⟩ := h.pages.edit h.words (hm.trans (ht.trans h.fits)) i.isLt (encodePage x)
  exact ⟨h.frame.trans (e.widen le_rfl (hm.trans ht)),h.fits.trans_eq e.size.symm,
    by simp [h.words],h.count,t,h.ids.keep e (Or.inr le_rfl),
    (e.read (Or.inr hm)).trans h.cursor⟩

theorem Mirror.setId (h : Mirror k orig a r) {j : ℕ} (hj : j < m) (i : Fin m) :
    Mirror k orig (Slab.setId n k a j i)
      { r with ids := r.ids.setIfInBounds j i } := by
  have hl : k ≤ idsAt n m k := Nat.le_add_right _ _
  have ht : topAt n m k ≤ stop n m k := Nat.le_add_right _ _
  obtain ⟨e,t⟩ := h.ids.edit h.count (ht.trans h.fits) hj i
  exact ⟨h.frame.trans (e.widen hl ht),h.fits.trans_eq e.size.symm,
    h.words,by simp [h.count],h.pages.keep e (Or.inl le_rfl),t,
    (e.read (Or.inr le_rfl)).trans h.cursor⟩

theorem Mirror.setTop (h : Mirror k orig a r) (j : ℕ) :
    Mirror k orig (Slab.setTop n m k a j)
      { r with cursor := narrow (cursorWidth m) j } := by
  have hl : k ≤ idsAt n m k := Nat.le_add_right _ _
  have hm : idsAt n m k ≤ topAt n m k := Nat.le_add_right _ _
  obtain ⟨e,t⟩ := store_spec (a := a) (k := topAt n m k) (narrow (cursorWidth m) j) h.fits
  exact ⟨h.frame.trans (e.widen (hl.trans hm) le_rfl),h.fits.trans_eq e.size.symm,
    h.words,h.count,h.pages.keep e (Or.inl hm),h.ids.keep e (Or.inl le_rfl),t⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
