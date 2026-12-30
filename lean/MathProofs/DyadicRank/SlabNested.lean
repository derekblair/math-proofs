import MathProofs.DyadicRank.SlabReturn

/-! A sibling region may use different page and vertex counts.
After its edits the older region keeps every read. The new bank
becomes the reference for the older region's next frame. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
open Cache.Slots.Deferred (cursorWidth)
variable {n m k l z : ℕ} {orig a b : Bank} {r : PageStore n m}

theorem Mirror.below (h : Mirror k orig a r) (e : Window l z a b) (hl : stop n m k ≤ l) :
    Mirror k b b r := by
  have hm : idsAt n m k ≤ topAt n m k := Nat.le_add_right _ _
  have ht : topAt n m k ≤ stop n m k := Nat.le_add_right _ _
  have hc : topAt n m k + cursorWidth m ≤ l := hl
  exact ⟨Window.refl _ _ _,h.fits.trans_eq e.size.symm,h.words,h.count,
    h.pages.keep e (Or.inl (hm.trans (ht.trans hl))),h.ids.keep e (Or.inl (ht.trans hl)),
    (e.read (Or.inl hc)).trans h.cursor⟩

theorem Mirror.nested (h : Mirror k orig a r) {u v : ℕ}
    (hf : stop u v (stop n m k) ≤ a.size) (ops : List (PageOp u v)) :
    let endOfParent := stop n m k
    let b := Slab.run endOfParent (reserve u v endOfParent a).2 ops
    Mirror k b b r ∧ ∃ (q : PageStore u v) (t : Pages u v),
      Mirror endOfParent a b q ∧ Backed q t ∧
      (reclaim u v endOfParent (stop u v endOfParent) b = some endOfParent ↔
        occupiedPages q = ∅) := by
  obtain ⟨_,e,q,t,hq,ht,_,_⟩ := reserve_run hf ops
  exact ⟨h.below e le_rfl,q,t,hq,ht,(hq.reclaim_iff ht).trans
    ⟨And.right,fun he => ⟨rfl,he⟩⟩⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
