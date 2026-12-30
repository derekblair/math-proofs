import MathProofs.DyadicRank.FlatEdit

/-! Scan on the shared bank, then either return it unchanged
or open the gap and write both fields. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank)
open Arena (Word)
variable {m c k w : ℕ} {a : Pool m c} {b : Bank}

def insert (k m c : ℕ) (b : Bank) (x : Word w) : (Option ℕ × Bank) × ℕ :=
  let j := findGap k c b m 0
  let z := tally k c b m
  if 0 < w ∧ j.1 < m ∧ z.1+w ≤ c then
    let p := tally k c b j.1
    let t := grow k m c j.1 p.1 z.1 b x
    ((some j.1,t.1),j.2+z.2+p.2+t.2)
  else ((none,b),j.2+z.2)

theorem Image.insert_eq (h : Image k a b) (x : Word w) :
    let t := insert k m c b x
    let s := a.insert x
    t.1.1 = s.1.1 ∧ t.2 = s.2 ∧ Changed k b t.1.2 s.1.2 := by
  have hm := h.tally_eq le_rfl
  have hi := h.tally_eq (gap_spec a).1
  by_cases hr : a.Room w
  · obtain ⟨e,hp⟩ := h.grow hr x
    unfold Pool.Room at hr
    simp only [insert,h.gap_eq,hm,hi,Compaction.insert_eq h.fits,Pool.Room,ite_eq_left hr,hp]
    refine ⟨trivial,?_,e⟩
    simp only [Pool.insertCost,Pool.scanCost,Nat.add_assoc]
  · unfold Pool.Room at hr
    simp only [insert,h.gap_eq,hm,Compaction.insert_eq h.fits,Pool.Room,ite_eq_right hr]
    exact ⟨trivial,rfl,h.idle⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
