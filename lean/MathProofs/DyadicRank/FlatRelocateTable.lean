import MathProofs.DyadicRank.FlatRelocateCells

/-! Recode one directory cell at a time and accumulate the exact
number of payload bits to copy. The count includes both ports. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {k m c l s d i : ℕ} {a : Pool m c} {b u : Bank}

def retable (k c l d : ℕ) (b u : Bank) : ℕ → (Bank × ℕ) × ℕ
  | 0 => ((u,0),0)
  | j+1 =>
    let t := retable k c l d b u j
    let x := cell k c b j
    ((mark l d j x.1.val t.1.1,t.1.2+x.1.val),t.2+(x.2+cursorWidth d))

theorem Image.retable_spec (h : Image k a b) (g : Image l (boot s d).1 u)
    (hm : m ≤ s) (hd : a.pos m ≤ d) (hi : i ≤ m) :
    let t := retable k c l d b u i
    t.1.2 = a.pos i ∧ t.2 = i*(cursorWidth c+cursorWidth d) ∧
      ∃ q : Pool s d, Changed l u t.1.1 q ∧ Retabled a q i := by
  induction i with
  | zero =>
    rw [retable,Nat.zero_mul]
    exact ⟨rfl,rfl,_,g.idle,Retabled.start a s d⟩
  | succ j ih =>
    obtain ⟨hp,hf,q,v,e⟩ := ih (by omega)
    have hj : j < s := Nat.lt_of_lt_of_le hi hm
    obtain ⟨hx,hy⟩ := e.next v.image.fits hj ((pos_mono a hi).trans hd)
    obtain ⟨hu,hw⟩ := v.image.finish hj v.image.data (Window.refl _ _ _) hx
    have hl : (cell k c b j).1.val = a.len j := congrArg Prod.fst (h.cell_eq hi)
    have hc : (cell k c b j).2 = cursorWidth c := congrArg Prod.snd (h.cell_eq hi)
    simp only [retable,hp,hf,hl,hc,Nat.succ_mul]
    exact ⟨rfl,trivial,_,⟨hu,v.frame.trans hw⟩,hy⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
