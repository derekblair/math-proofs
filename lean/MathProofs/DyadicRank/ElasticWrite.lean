import MathProofs.DyadicRank.ElasticGrow
import MathProofs.DyadicRank.ElasticScan

/-! Commit the new payload before setting its live flag. The
natural-number index of every other word retains its meaning. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic
open Arena (Word narrow)
open Slab (Bank Window load store store_spec)
variable {w i : ℕ} {s : Store w}

def write (a : Bank) (i : ℕ) (x : Word w) :=
  store (start w i) (narrow 1 1) (store (start w i+1) x a)

theorem write_spec {a : Bank} (x : Word w) (hf : start w i+1+w ≤ a.size) :
    Window (start w i) (start w i+1+w) a (write a i x) ∧
      view w (write a i x) i = some x := by
  obtain ⟨e,r⟩ := store_spec x hf
  have hb : start w i+1 ≤ (store (start w i+1) x a).size := by rw [e.size]; omega
  obtain ⟨f,t⟩ := store_spec (narrow 1 1) hb
  have hr : load w (start w i+1) (write a i x) = x := (f.read (Or.inr le_rfl)).trans r
  refine ⟨(e.widen (Nat.le_succ _) le_rfl).trans (f.widen le_rfl (Nat.le_add_right _ _)),?_⟩
  have ht : flag w (write a i x) i = 1 := congrArg Fin.val t
  rw [view,ite_eq_left ht,hr]

def Store.room (s : Store w) (i : ℕ) := if i = s.count then s.grow else s

theorem room_spec (h : s.Fits) (hi : i ≤ s.count) :
    (s.room i).Fits ∧ i < (s.room i).count ∧
      (∀ j, j ≠ i → (s.room i).read j = s.read j) ∧
      (s.room i).count = if i = s.count then s.count+1 else s.count := by
  by_cases he : i = s.count
  · subst i
    rw [Store.room,ite_eq_left rfl,ite_eq_left rfl]
    exact ⟨grow_fits h,Nat.lt_succ_self _,fun _ hn => grow_away h hn,rfl⟩
  · rw [Store.room,ite_eq_right he,ite_eq_right he]
    exact ⟨h,by omega,fun _ _ => rfl,rfl⟩

def Store.insert (s : Store w) (x : Word w) : Store w :=
  let i := s.next
  let t := s.room i
  ⟨t.count,write t.bits i x⟩

theorem insert_spec (h : s.Fits) (x : Word w) :
    (s.insert x).Fits ∧ (s.insert x).read s.next = some x ∧
      (∀ j, j ≠ s.next → (s.insert x).read j = s.read j) ∧
      (s.insert x).count = if s.next = s.count then s.count+1 else s.count := by
  obtain ⟨hf,hi,ha,hc⟩ := room_spec h (next_spec s).1
  let t := s.room s.next
  have hs : t.bits.size = start w t.count := hf
  obtain ⟨e,r⟩ := write_spec x ((separated w hi).trans_eq hs.symm)
  refine ⟨e.size.trans hs,?_,?_,hc⟩
  · change (if s.next < t.count then view w (write t.bits s.next x) s.next else none) = _
    rw [ite_eq_left hi,r]
  · intro j hn
    rw [← ha j hn]
    change (if j < t.count then view w (write t.bits s.next x) j else none) = t.read j
    rw [view_away e hn,Store.read]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic
