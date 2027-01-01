import MathProofs.DyadicRank.StoredEmitKeysFile

/-! The same temporary buffer serves the two recursive calls. The
gap between the active interval and that buffer can contain the
unprocessed right half, a second file, or names awaiting relocation. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Lookup (Packed)

structure Band (src stop tmp top : ℕ) (b u : Bank) : Prop where
  window : Window src top b u
  gap : ∀ {p w : ℕ} {xs : List ℕ}, Packed p w b xs → stop ≤ p →
    p+w*xs.length ≤ tmp → Packed p w u xs

variable {src stop tmp top s e t d : ℕ} {b u v : Bank}

theorem Band.refl (src stop tmp top : ℕ) (b : Bank) : Band src stop tmp top b b :=
  ⟨Window.refl ..,fun h _ _ => h⟩

theorem Band.trans (hu : Band src stop tmp top b u) (hv : Band src stop tmp top u v) :
    Band src stop tmp top b v :=
  ⟨hu.window.trans hv.window,fun h l r => hv.gap (hu.gap h l r) l r⟩

theorem Band.widen (h : Band src stop tmp top b u)
    (hs : s ≤ src) (he : stop ≤ e) (ht : t ≤ tmp) (hd : top ≤ d) : Band s e t d b u :=
  ⟨h.window.widen hs hd,fun hp hl hr => h.gap hp (he.trans hl) (hr.trans ht)⟩

theorem Band.of_writes (ha : Window tmp top b u) (hb : Window src stop u v)
    (hl : src ≤ tmp) (hh : stop ≤ top) : Band src stop tmp top b v :=
  ⟨(ha.widen hl le_rfl).trans (hb.widen le_rfl hh),
    fun h l r => (h.keep ha (.inl r)).keep hb (.inr l)⟩

def half (k : ℕ) := (k+1)/2

theorem split {xs : List ℕ} {k : ℕ} (h : xs.length ≤ 2^(k+1)) :
    let x := xs.take (half xs.length)
    let y := xs.drop (half xs.length)
    x.length = half xs.length ∧ y.length = xs.length - half xs.length ∧
    x.length ≤ 2^k ∧ y.length ≤ 2^k ∧ x.length + y.length = xs.length ∧
    orderedKeys xs = (orderedKeys x).merge (orderedKeys y) (fun a b => a ≤ b) := by
  intro x y
  have hx : x.length = half xs.length := by
    rw [List.length_take,min_eq_left (by unfold half; omega)]
  have hy : y.length = xs.length - half xs.length := List.length_drop
  rw [pow_succ] at h
  have hl : y.length ≤ x.length ∧ x.length ≤ y.length+1 := by
    unfold half at hx hy
    omega
  refine ⟨hx,hy,?_,?_,?_,?_⟩
  · unfold half at hx; omega
  · unfold half at hy; omega
  · unfold half at hx hy; omega
  · have he : x ++ y = xs := List.take_append_drop ..
    exact (congrArg orderedKeys he.symm).trans (List.mergeSort_append x y hl.1 hl.2)

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort
