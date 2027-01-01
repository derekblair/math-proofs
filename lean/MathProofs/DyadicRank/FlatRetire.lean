import MathProofs.DyadicRank.FlatEdit

/-! Test the handle before any access. For a nonempty cell, move
the entire tail down before writing zero to the directory. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank)
variable {m c k i : ℕ} {a : Pool m c} {b : Bank}

def shrink (k m c i p w z : ℕ) (b : Bank) :=
  let q := base k m c
  let t := left (q+(p+w)) (q+p) b (z-(p+w))
  (mark k c i 0 t.1,t.2+cursorWidth c)

theorem Image.shrink (h : Image k a b) (hi : i < m) :
    let t := shrink k m c i (a.pos i) (a.len i) (a.pos m) b
    Changed k b t.1 (a.close i) ∧ t.2 = 2*a.tailSize i+cursorWidth c := by
  have hp := pos_sep a hi
  have hc := h.fits.bound
  have hs : a.pos i+a.len i+a.tailSize i ≤ a.data.size := by
    rw [h.fits.data,Pool.tailSize]
    omega
  obtain ⟨hd,e,hl⟩ := h.data.down (Nat.le_add_right (a.pos i) (a.len i)) hs
  rw [h.fits.data] at e
  obtain ⟨ht,hf⟩ := h.finish (w := 0) hi hd e (close_fits h.fits hi)
  exact ⟨⟨ht,hf⟩,congrArg (· + cursorWidth c) hl⟩

def retire (k m c : ℕ) (b : Bank) (i : ℕ) : (Bool × Bank) × ℕ :=
  if i < m then
    let r := cell k c b i
    if r.1.val = 0 then ((false,b),r.2) else
      let p := tally k c b i
      let z := tally k c b m
      let t := shrink k m c i p.1 r.1.val z.1 b
      ((true,t.1),r.2+p.2+z.2+t.2)
  else ((false,b),0)

theorem Image.retire_eq (h : Image k a b) (i : ℕ) :
    let t := retire k m c b i
    let s := a.retire i
    t.1.1 = s.1.1 ∧ t.2 = s.2 ∧ Changed k b t.1.2 s.1.2 := by
  by_cases hi : i < m
  · have hv : (cell k c b i).1.val = a.len i := congrArg Prod.fst (h.cell_eq hi)
    have hw : (cell k c b i).2 = cursorWidth c :=
      Slab.fetch_probes (cursorWidth c) (k+i*cursorWidth c) b
    simp only [retire,Compaction.retire_eq h.fits,ite_eq_left hi,hv,hw,h.tally_eq hi.le,h.tally_eq le_rfl]
    by_cases hz : a.len i = 0
    · simp only [ite_eq_left hz]
      exact ⟨trivial,trivial,h.idle⟩
    · obtain ⟨e,hp⟩ := h.shrink hi
      simp only [ite_eq_right hz,hp]
      exact ⟨trivial,(Nat.add_assoc _ _ _).symm,e⟩
  · simp only [retire,Compaction.retire_eq h.fits,ite_eq_right hi]
    exact ⟨trivial,trivial,h.idle⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
