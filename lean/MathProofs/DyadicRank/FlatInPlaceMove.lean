import MathProofs.DyadicRank.FlatInPlaceImage

/-! Shift live payload up before the first directory write. The
two moves may overlap their own sources. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window load store)
variable {b : Bank} {m c s d : ℕ} {a : Pool m c}

def reshape (m c s d live : ℕ) (b : Bank) :=
  let t := right (base 0 m c) (base 0 s d) b live
  let u := spread m (cursorWidth c) (cursorWidth d) t.1 s 0
  (u.1,t.2+u.2)

theorem reshape_spec (h : Image 0 a b) (hm : m ≤ s) (hc : c ≤ d)
    (hs : stop 0 s d ≤ b.size) :
    let t := reshape m c s d (a.pos m) b
    t.2 = 2*a.pos m+(m*cursorWidth c+s*cursorWidth d) ∧
      ∃ q : Pool s d, Changed 0 b t.1 q ∧ Retabled a q m ∧
        ∀ i w, q.read i w = a.read i w := by
  have hu : cursorWidth c ≤ cursorWidth d := Nat.clog_mono_right 2 (Nat.succ_le_succ hc)
  have hb : base 0 m c ≤ base 0 s d := Nat.add_le_add_left (Nat.mul_le_mul hm hu) 0
  have hd := h.fits.bound.trans hc
  have hl : base 0 s d+a.pos m ≤ stop 0 s d := Nat.add_le_add_left hd _
  obtain ⟨g,hg⟩ := right_spec hb (hl.trans hs)
  have hv : s*cursorWidth d ≤ base 0 s d := Nat.le_add_left _ _
  have he := (hv.trans (Nat.le_add_right _ d)).trans (hs.trans_eq g.frame.size.symm)
  have hi : (0+s)*cursorWidth d ≤ (right (base 0 m c) (base 0 s d) b (a.pos m)).1.size :=
    by rw [Nat.zero_add]; exact he
  obtain ⟨f,hr,hf⟩ := spread_spec hu hi m
  simp only [Nat.zero_add,Nat.zero_mul,Nat.sub_zero,min_eq_right hm] at f hr hf
  have hw : Window 0 (stop 0 s d) b (reshape m c s d (a.pos m) b).1 :=
    (g.frame.widen (Nat.zero_le _) hl).trans
      (f.widen le_rfl (hv.trans (Nat.le_add_right _ _)))
  refine ⟨congrArg₂ Nat.add hg hf,?_⟩
  have ht (j : ℕ) (hj : j < s) :
      (load (cursorWidth d) (j*cursorWidth d) (reshape m c s d (a.pos m) b).1).val =
        if j < m then a.len j else 0 := by
    simp only [reshape,hr j (Nat.zero_le _) hj]
    by_cases hj' : j < m
    · have hz : j*cursorWidth c+cursorWidth c ≤ base 0 s d :=
        (cell_end _ hj').trans ((Nat.le_add_left _ _).trans hb)
      rw [lengthAt_keep g.frame hz]
      simp only [lengthAt,ite_eq_left hj']
      have ht := h.table.read (h.fits.addresses hj').1
      rw [Nat.zero_add] at ht
      exact congrArg Fin.val ht
    · simp only [lengthAt,ite_eq_right hj']
  obtain ⟨q,e,r,p⟩ := recover hm hd (hs.trans_eq hw.size.symm) ht (by
    intro j hj
    exact (f.same _ (Or.inr (hv.trans (Nat.le_add_right _ _)))).trans
      ((g.bits j hj).trans (h.data.bits j ((hj.trans_le h.fits.bound).trans_eq h.fits.data.symm))))
  exact ⟨q,⟨e,hw⟩,r,p⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
