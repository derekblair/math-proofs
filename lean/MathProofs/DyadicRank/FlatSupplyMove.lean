import MathProofs.DyadicRank.FlatSupplyMigrate
import MathProofs.DyadicRank.FlatRead

/-! Relocate to a separately addressed block. Both the first vacant
handle and every guarded read survive the change in layout. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {A B k m c s d : ℕ} {a : Pool m c} {b : Memory A}

theorem migrate_ok (hb : Ready b) (h : Image k a b.data)
    (hm : m ≤ s) (hd : a.pos m ≤ d) (hz : stop 0 s d < 2^B) :
    let t := migrate B k m c s d b
    let u := t.1.2
    let g := gateBill A m c s d
    t.1.1 = true ∧ Sized u (stop 0 s d) ∧
      t.2 = (g.1+(m*(cursorWidth c+cursorWidth d)+2*a.pos m),g.2+setup B 0 s d+bill u) ∧
      ∃ q : Pool s d, Image 0 q u.data ∧ q.pos s = a.pos m ∧ q.gap = a.gap ∧
        ∀ i w, q.read i w = a.read i w := by
  obtain ⟨he,hu,hi,_⟩ := supply hz
  obtain ⟨q,e,f,hr,hp⟩ := h.relocated hi hm hd
  have hf : m ≤ s ∧ a.pos m ≤ d := ⟨hm,hd⟩
  simp only [migrate,h.moveGate_eq (hb.stop_lt h),decide_eq_true_eq,ite_eq_left hf,he,hp]
  exact ⟨trivial,hu.update _ e.frame.size,rfl,q,e.image,f.total,f.gap_eq hm,hr⟩

theorem migrate_iff (hb : Ready b) (h : Image k a b.data) (B s d : ℕ) :
    (migrate B k m c s d b).1.1 = true ↔
      (m ≤ s ∧ a.pos m ≤ d) ∧ stop 0 s d < 2^B := by
  by_cases hf : m ≤ s ∧ a.pos m ≤ d
  · by_cases hz : stop 0 s d < 2^B
    · exact iff_of_true (migrate_ok hb h hf.1 hf.2 hz).1 ⟨hf,hz⟩
    · simp [migrate_overflow hb h hf (le_of_not_gt hz),hz]
  · simp [migrate_skip hb h hf B,hf]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
