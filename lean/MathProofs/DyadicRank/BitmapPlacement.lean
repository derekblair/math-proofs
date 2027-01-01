import MathProofs.DyadicRank.BitmapRelease

/-! Search the two bitmaps independently. Their first holes need
not start at corresponding addresses. Test the table slot as well
before committing either interval. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Reservation (Lengths)
variable {n i : ℕ} {a : Heap n} {k : Lengths n}

def vacant (a : Heap n) (i : ℕ) : Bool :=
  match a.book[i]? with
  | some none => true
  | _ => false

theorem vacant_iff (a : Heap n) (i : ℕ) :
    vacant a i = true ↔ a.book[i]? = some none := by
  unfold vacant
  cases a.book[i]? with
  | none => simp
  | some s => cases s <;> simp

def test (a : Heap n) (i : ℕ) (k : Lengths n) : Bool × Lengths n :=
  let h := search a.heads k.heads
  let d := search a.data k.data
  (vacant a i && (h.ok && d.ok),⟨h.base,d.base⟩)

def base (a : Heap n) (k : Lengths n) : Lengths n :=
  ⟨(search a.heads k.heads).base,(search a.data k.data).base⟩

def Available (a : Heap n) (i : ℕ) (k : Lengths n) : Prop :=
  a.book[i]? = some none ∧ (∃ j, Hole a.heads k.heads.val j) ∧ ∃ j, Hole a.data k.data.val j

theorem test_iff (ha : Valid a) (i : ℕ) (k : Lengths n) :
    (test a i k).1 = true ↔ Available a i k := by
  simp only [test,Bool.and_eq_true,vacant_iff,search_iff a.heads k.heads ha.heads,
    search_iff a.data k.data ha.data,Available]

structure Site (a : Heap n) (i : ℕ) (k b : Lengths n) : Prop where
  empty : a.book[i]? = some none
  heads : Hole a.heads k.heads.val b.heads.val
  data : Hole a.data k.data.val b.data.val

theorem found (ha : Valid a) (h : Available a i k) : Site a i k (base a k) := by
  have hh := (search_iff a.heads k.heads ha.heads).mpr h.2.1
  have hd := (search_iff a.data k.data ha.data).mpr h.2.2
  exact ⟨h.1,((search_spec a.heads k.heads ha.heads).hit hh).1,
    ((search_spec a.data k.data ha.data).hit hd).1⟩

theorem least (ha : Valid a) {b : Lengths n} (h : Site a i k b) :
    (base a k).heads.val ≤ b.heads.val ∧ (base a k).data.val ≤ b.data.val :=
  ⟨((search_spec a.heads k.heads ha.heads).least _ h.heads).2,
    ((search_spec a.data k.data ha.data).least _ h.data).2⟩

theorem reuse (ha : Valid a) {t : Ticket n} (ht : slot a i = some t) :
    let b := (release a i).2
    Available b i t.count ∧ (base b t.count).heads.val ≤ t.h0.val ∧
      (base b t.count).data.val ≤ t.d0.val := by
  obtain ⟨hr,hb⟩ := release_spec ha ht
  rw [hr]
  have hs : Site (clearSlot a i t) i t.count t.base := ⟨hb.empty,hb.heads,hb.data⟩
  exact ⟨⟨hb.empty,⟨_,hb.heads⟩,⟨_,hb.data⟩⟩,least hb.valid hs⟩

def store (a : Heap n) (b : Lengths n) : Pool.Store n := ⟨a.mem,b⟩

theorem Site.room {b : Lengths n} (h : Site a i k b) (ha : Valid a) :
    Pool.Valid (store a b) ∧ Pool.Room (store a b) k := by
  have hh := h.heads.1.trans_eq ha.left
  have hd := h.data.1.trans_eq ha.right
  exact ⟨⟨ha.left.symm.trans_lt ha.heads,ha.right.symm.trans_lt ha.data,
    (Nat.le_add_right _ _).trans hh,(Nat.le_add_right _ _).trans hd⟩,hh,hd⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
