import MathProofs.DyadicRank.BitmapPlacement

/-! Publish a ticket only after the two arrays have been written.
The same proof treats empty image runs and a completely empty job list. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Packed (Table headWidth dataWidth)
variable {n i : ℕ} {a : Heap n} {t : Ticket n}

def install (a : Heap n) (i : ℕ) (mem : Table n) (t : Ticket n) : Heap n :=
  ⟨mem,(mark a.heads t.h0 t.h1 true).1,(mark a.data t.d0 t.d1 true).1,
    a.book.setIfInBounds i (some t)⟩

theorem install_edit (h : a.book[i]? = some none) (mem : Table n) (t : Ticket n) :
    Edit (slot a) (slot (install a i mem t)) i none (some t) := by
  have hi : i < a.book.size := by
    by_contra hn
    rw [Array.getElem?_eq_none (le_of_not_gt hn)] at h
    contradiction
  exact edit_slot (by simp [slot,h]) hi rfl

theorem install_valid (ha : Valid a) (h : Site a i t.count t.base) (hs : Sized t)
    {mem : Table n} (hl : mem.headers.size = a.mem.headers.size)
    (hr : mem.images.size = a.mem.images.size) :
    Valid (install a i mem t) := by
  have e := install_edit h.empty mem t
  have hh := h.heads
  have hd := h.data
  unfold Hole at hh hd
  rw [← hs.heads] at hh
  rw [← hs.data] at hd
  have wh := (mark_spec a.heads t.h0 t.h1 true hh.1).1
  have wd := (mark_spec a.data t.d0 t.d1 true hd.1).1
  refine ⟨wh.size.trans_lt ha.heads,wd.size.trans_lt ha.data,wh.size.trans (ha.left.trans hl.symm),
    wd.size.trans (ha.right.trans hr.symm),ha.headers.insert e hh.1 hh.2 wh,
    ha.images.insert e hd.1 hd.2 wd,?_⟩
  intro l s he
  by_cases eq : l = i
  · subst l
    rw [e.new] at he
    exact Option.some.inj he ▸ hs
  rw [e.other l eq] at he
  exact ha.lengths l s he

theorem install_fee (h : Site a i t.count t.base) (hs : Sized t) :
    (mark a.heads t.h0 t.h1 true).2 + (mark a.data t.d0 t.d1 true).2 =
      writeFee (headWidth n) t.count.heads.val + writeFee (dataWidth n) t.count.data.val := by
  have hh := hs.heads.trans_le h.heads.1
  have hd := hs.data.trans_le h.data.1
  rw [(mark_spec a.heads t.h0 t.h1 true hh).2,(mark_spec a.data t.d0 t.d1 true hd).2,
    hs.heads,hs.data,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]

private theorem unchanged {α : Type} {D k j : ℕ} {u v : Array α} {b : Arena.Word D}
    {ys : List α} {flags : Array Bool} (hw : Pool.Window u v b ys) (hy : ys.length = k)
    (h : Hole flags k b.val) (hj : flags[j]? = some true) : v[j]? = u[j]? := by
  by_cases hl : j < b.val
  · exact hw.below j hl
  by_cases hr : b.val+k ≤ j
  · exact hw.above j (by rw [hy]; exact hr)
  rw [h.2 j (le_of_not_gt hl) (lt_of_not_ge hr)] at hj
  cases hj

theorem install_keeps (ha : Valid a) (h : Site a i t.count t.base)
    {mem : Table n} {js : List (Job n)}
    (hh : Pool.Window a.mem.headers mem.headers t.h0 (Packed.directory t.d0.val js))
    (hd : Pool.Window a.mem.images mem.images t.d0 (Packed.contents js))
    (he : js.length = t.count.heads.val) (hu : (Packed.contents js).length = t.count.data.val)
    (l : ℕ) (hl : l ≠ i) : Keeps a (install a i mem t) l := by
  refine ⟨(install_edit h.empty mem t).other l hl,?_,?_⟩
  · intro s hs j hx hy
    exact unchanged hh ((Packed.directory_length _ _).trans he) h.heads
      ((ha.headers.busy j).mpr ⟨l,s,hs,hx,hy⟩)
  · intro s hs j hx hy
    exact unchanged hd hu h.data ((ha.images.busy j).mpr ⟨l,s,hs,hx,hy⟩)

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
