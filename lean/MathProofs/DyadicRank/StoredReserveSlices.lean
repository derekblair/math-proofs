import MathProofs.DyadicRank.StoredReserveAccess

/-! A local replacement preserves every other view, even if one or
more intervening reserves have length zero. -/
noncomputable section
namespace DyadicRank.StoredReserve
open Arena (Word)
open StoredArena (start start_bound end_bound separate)
open StoredOrder (off)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (Slice)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window store store_spec)

abbrev Files (ws : List ℕ) := Fin ws.length → Bank

structure Image (k : ℕ) (ws : List ℕ) (f : Files ws) (d : Bank) : Prop where
  size : ∀ i, (f i).size = ws[i.val]
  view : ∀ i, Slice (start k ws i.val) (f i) d

variable {ws : List ℕ} {k w j : ℕ} {f : Files ws} {d : Bank}

def emptyFiles (ws : List ℕ) : Files ws := fun i => Array.replicate ws[i.val] off

theorem installed (hd : k+ws.sum ≤ d.size) :
    Image k ws (emptyFiles ws) (install k ws d).2.1 := by
  obtain ⟨_,hw,hz,_⟩ := install_spec hd
  have hs (i : Fin ws.length) : (emptyFiles ws i).size = ws[i.val] :=
    Array.size_replicate
  refine ⟨hs,?_⟩
  intro i
  have hl := (start_bound k ws i.val).1
  have he := end_bound k i.isLt
  refine ⟨by rw [hs,hw.size]; exact he.trans hd,?_⟩
  intro t ht
  have ht' := ht
  rw [hs] at ht'
  rw [hz (start k ws i.val+t) (by omega) (by omega),Array.getElem?_eq_getElem ht]
  exact congrArg some (Array.getElem_replicate ht).symm

def replace (f : Files ws) (i : Fin ws.length) (j : ℕ) (x : Word w) : Files ws :=
  Function.update f i (store j x (f i))

theorem Image.replace_word (h : Image k ws f d) (i : Fin ws.length)
    (hj : j+w ≤ ws[i.val]) (x : Word w) :
    let b := store (start k ws i.val+j) x d
    Window k (k+ws.sum) d b ∧ Image k ws (replace f i j x) b := by
  let l := start k ws i.val
  have he : l+ws[i.val] ≤ k+ws.sum := end_bound k i.isLt
  have hl : k ≤ l := (start_bound k ws i.val).1
  have hs : j+w ≤ (f i).size := hj.trans_eq (h.size i).symm
  have hd : l+j+w ≤ d.size := by
    rw [Nat.add_assoc]
    exact (Nat.add_le_add_left hs _).trans (h.view i).space
  have hw := (store_spec x hd).1
  have hm : Window l (l+ws[i.val]) d (store (l+j) x d) :=
    hw.widen (Nat.le_add_right _ _) (by omega)
  refine ⟨hm.widen hl he,?_,?_⟩
  · intro t
    by_cases ht : t = i
    · subst t
      rw [replace,Function.update_self]
      exact (store_spec x hs).1.size.trans (h.size i)
    · rw [replace,Function.update_of_ne ht,h.size]
  · intro t
    by_cases ht : t = i
    · subst t
      rw [replace,Function.update_self]
      exact (h.view i).write hs x
    · rw [replace,Function.update_of_ne ht]
      apply (h.view t).keep hm
      rw [h.size]
      rcases lt_or_gt_of_ne ht with ht'|ht'
      · exact Or.inl (separate k ht' t.isLt)
      · exact Or.inr (separate k ht' i.isLt)

end DyadicRank.StoredReserve
