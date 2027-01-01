import MathProofs.DyadicRank.SlabLayout

/-! Reserve a prefix of the caller's free space. A capacity refusal
does no work on the bank. Initialization may use the word store
temporarily and drops it once the bit image has been written. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
open Cache.Slots.Deferred (cursorWidth)
variable {n m k : ℕ} {a : Bank} {r : PageStore n m} {s : Pages n m}

def place (k : ℕ) (a : Bank) (r : PageStore n m) :=
  let b := copy k id r.words a m
  let c := copy (idsAt n m k) (indexCode m).write r.ids b m
  store (topAt n m k) r.cursor c

theorem place_spec (h : Backed r s) (hf : stop n m k ≤ a.size) :
    Mirror k a (place k a r) r := by
  have hl : k ≤ idsAt n m k := Nat.le_add_right _ _
  have hm : idsAt n m k ≤ topAt n m k := Nat.le_add_right _ _
  have ht : topAt n m k ≤ stop n m k := Nat.le_add_right _ _
  have hs : r.ids.size = m := by
    obtain ⟨xs,hx⟩ := h.sound
    change r.stack.cells.size = m
    rw [h.stack,hx.stack.size]
  let b := copy k id r.words a m
  let c := copy (idsAt n m k) (indexCode m).write r.ids b m
  have hb : k+m*pageWidth n ≤ a.size := hm.trans (ht.trans hf)
  obtain ⟨e,t⟩ := copy_spec id r.words hb
  have hc : idsAt n m k+m*cursorWidth m ≤ b.size := (ht.trans hf).trans_eq e.size.symm
  obtain ⟨u,v⟩ := copy_spec (indexCode m).write r.ids hc
  obtain ⟨z,y⟩ := store_spec (a := c) (k := topAt n m k) r.cursor
    (hf.trans_eq (u.size.trans e.size).symm)
  have hw : Window k (stop n m k) a (place k a r) :=
    ((e.widen le_rfl (hm.trans ht)).trans (u.widen hl ht)).trans
      (z.widen (hl.trans hm) le_rfl)
  exact ⟨hw,hf.trans_eq hw.size.symm,h.size,hs,
    (t.keep u (Or.inl le_rfl)).keep z (Or.inl hm),v.keep z (Or.inl le_rfl),y⟩

def reserve (n m k : ℕ) (a : Bank) : Option ℕ × Bank :=
  if stop n m k ≤ a.size then
    match boot n m with
    | none => (none,a)
    | some (r,_) => (some (stop n m k),place k a r)
  else (none,a)

theorem reserve_short (hf : a.size < stop n m k) : reserve n m k a = (none,a) := by
  rw [reserve,ite_eq_right (not_le_of_gt hf)]

theorem reserve_spec (hf : stop n m k ≤ a.size) :
    ∃ r s, boot n m = some (r,startup n m) ∧ Inventory s (List.finRange m) ∧
      Backed r s ∧ (reserve n m k a).1 = some (stop n m k) ∧
      Mirror k a (reserve n m k a).2 r := by
  obtain ⟨r,s,he,_,hx,h⟩ := boot_spec n m
  refine ⟨r,s,he,hx,h,?_⟩
  rw [reserve,ite_eq_left hf,he]
  exact ⟨rfl,place_spec h hf⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
