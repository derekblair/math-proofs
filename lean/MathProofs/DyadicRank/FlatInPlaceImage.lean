import MathProofs.DyadicRank.FlatInPlaceView

/-! Recover a pool and all guarded reads from the final absolute
cell values and the live prefix. The unused payload may be dirty. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window load store)
variable {b : Bank} {m c s d : ℕ} {a : Pool m c}

theorem recover (hm : m ≤ s) (hd : a.pos m ≤ d) (hs : stop 0 s d ≤ b.size)
    (ht : ∀ j < s, (load (cursorWidth d) (j*cursorWidth d) b).val =
      if j < m then a.len j else 0)
    (hp : ∀ j < a.pos m, b[base 0 s d+j]? = a.data[j]?) :
    ∃ q : Pool s d, Image 0 q b ∧ Retabled a q m ∧ ∀ i w, q.read i w = a.read i w := by
  have hv : 0+s*cursorWidth d ≤ b.size := (Nat.le_add_right _ d).trans hs
  obtain ⟨u,hu,tu⟩ := view_exists hv
  obtain ⟨v,hh,tv⟩ := view_exists (k := base 0 s d) (n := d) hs
  let q : Pool s d := ⟨u,v⟩
  have hr : Retabled a q m := by
    apply retabled_of hm
    intro j hj
    have e := tu.read ((cell_end (cursorWidth d) hj).trans_eq hu.symm)
    rw [Nat.zero_add] at e
    exact (congrArg Fin.val e.symm).trans (ht j hj)
  have hf : q.Fits := ⟨hu,hh,hr.total.trans_le hd⟩
  refine ⟨q,⟨hf,tu,tv⟩,hr,hr.read_eq hm ?_⟩
  intro j hj
  exact (tv.bits j ((hj.trans_le hd).trans_eq hh.symm)).symm.trans (hp j hj)

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
