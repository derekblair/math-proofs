import MathProofs.DyadicRank.BitmapTable

/-! Free any occupied slot by reading its endpoints from the table.
An absent or already empty slot cannot change either bitmap. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Packed (headWidth dataWidth)
variable {n i : ℕ} {a : Heap n} {t : Ticket n}

def clearSlot (a : Heap n) (i : ℕ) (t : Ticket n) : Heap n :=
  ⟨a.mem,(mark a.heads t.h0 t.h1 false).1,(mark a.data t.d0 t.d1 false).1,
    a.book.setIfInBounds i none⟩

def release (a : Heap n) (i : ℕ) : Bool × Heap n :=
  match slot a i with
  | none => (false,a)
  | some t => (true,clearSlot a i t)

theorem release_reject (a : Heap n) (i : ℕ) :
    release a i = (false,a) ↔ slot a i = none := by
  unfold release
  cases slot a i <;> simp

structure Freed (a b : Heap n) (i : ℕ) (t : Ticket n) : Prop where
  valid : Valid b
  mem : b.mem = a.mem
  size : b.book.size = a.book.size
  empty : b.book[i]? = some none
  heads : Hole b.heads t.count.heads.val t.h0.val
  data : Hole b.data t.count.data.val t.d0.val
  others : ∀ l, l ≠ i → Keeps a b l

theorem release_spec (ha : Valid a) (ht : slot a i = some t) :
    release a i = (true,clearSlot a i t) ∧ Freed a (clearSlot a i t) i t := by
  have hi := slot_bound ht
  have he : Edit (slot a) (slot (clearSlot a i t)) i (some t) none :=
    edit_slot ht hi rfl
  have hh := ha.headers.bound i t ht
  have hd := ha.images.bound i t ht
  have wh := (mark_spec a.heads t.h0 t.h1 false hh).1
  have wd := (mark_spec a.data t.d0 t.d1 false hd).1
  have hs := ha.lengths i t ht
  refine ⟨by rw [release,ht],⟨⟨wh.size.trans_lt ha.heads,wd.size.trans_lt ha.data,
    wh.size.trans ha.left,wd.size.trans ha.right,ha.headers.erase he wh,ha.images.erase he wd,
    ?_⟩,rfl,by simp [clearSlot],?_,?_,?_,?_⟩⟩
  · intro l s hl
    by_cases eq : l = i
    · subst l
      rw [he.new] at hl
      contradiction
    rw [he.other l eq] at hl
    exact ha.lengths l s hl
  · simp [clearSlot,Array.getElem?_setIfInBounds,hi]
  · rw [Hole,← hs.heads]
    exact ⟨hh.trans_eq wh.size.symm,wh.inside⟩
  · rw [Hole,← hs.data]
    exact ⟨hd.trans_eq wd.size.symm,wd.inside⟩
  · exact fun l hl => ⟨he.other l hl,fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩

theorem release_twice (ha : Valid a) (ht : slot a i = some t) :
    let b := (release a i).2
    release b i = (false,b) := by
  obtain ⟨hr,hb⟩ := release_spec ha ht
  rw [hr]
  change release (clearSlot a i t) i = (false,clearSlot a i t)
  exact (release_reject _ _).mpr (by simp only [slot,hb.empty,Option.getD_some])

theorem clear_fee (ha : Valid a) (ht : slot a i = some t) :
    (mark a.heads t.h0 t.h1 false).2 + (mark a.data t.d0 t.d1 false).2 =
      writeFee (headWidth n) t.count.heads.val + writeFee (dataWidth n) t.count.data.val := by
  have hs := ha.lengths i t ht
  rw [(mark_spec a.heads t.h0 t.h1 false (ha.headers.bound i t ht)).2,
    (mark_spec a.data t.d0 t.d1 false (ha.images.bound i t ht)).2,hs.heads,hs.data,
    Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
