import MathProofs.DyadicRank.SlabBits

/-! Writes preserve the surrounding bank. Disjoint fields can be
read before or after a write, even across a zero-width interval. -/
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
open Arena (Word narrow)
open Radix.PrimeTape (concatWord splitWord)
variable {a b c : Bank} {l h u v w k : ℕ}

structure Window (l h : ℕ) (a b : Bank) : Prop where
  size : b.size = a.size
  same : ∀ i : ℕ, i < l ∨ h ≤ i → b[i]? = a[i]?

theorem Window.refl (l h : ℕ) (a : Bank) : Window l h a a := ⟨rfl,fun _ _ => rfl⟩

theorem Window.widen (e : Window l h a b) (hl : u ≤ l) (hh : h ≤ v) : Window u v a b :=
  ⟨e.size,fun i hi => e.same i (by omega)⟩

theorem Window.trans (e : Window l h a b) (f : Window l h b c) : Window l h a c :=
  ⟨f.size.trans e.size,fun i hi => (f.same i hi).trans (e.same i hi)⟩

theorem Window.read (e : Window l h a b) (hk : k+w ≤ l ∨ h ≤ k) :
    load w k b = load w k a := by
  induction w generalizing k with
  | zero => rfl
  | succ w ih =>
    change concatWord (load w (k+1) b) (b[k]?.getD (narrow 1 0)) =
      concatWord (load w (k+1) a) (a[k]?.getD (narrow 1 0))
    rw [ih (k := k+1) (by omega),e.same k (by omega)]

theorem store_spec (z : Word w) (hk : k+w ≤ a.size) :
    Window k (k+w) a (store k z a) ∧ load w k (store k z a) = z := by
  induction w generalizing k a with
  | zero =>
    refine ⟨Window.refl _ _ _,?_⟩
    apply Fin.ext
    have hz := z.isLt
    rw [pow_zero] at hz
    change 0 = z.val
    omega
  | succ w ih =>
    let p := splitWord w 1 z
    let b := a.setIfInBounds k p.2
    have hi : k < a.size := by omega
    have hb : b.size = a.size := by simp [b]
    obtain ⟨e,r⟩ := ih (k := k+1) (a := b) p.1 (by rw [hb]; omega)
    change Window k (k+(w+1)) a (store (k+1) p.1 b) ∧
      concatWord (load w (k+1) (store (k+1) p.1 b))
        ((store (k+1) p.1 b)[k]?.getD (narrow 1 0)) = z
    refine ⟨⟨e.size.trans hb,?_⟩,?_⟩
    · intro i h
      rw [e.same i (by omega)]
      simp only [b,Array.getElem?_setIfInBounds,if_pos hi]
      split_ifs <;> first | rfl | omega
    · have here : b[k]? = some p.2 := by simp [b,Array.getElem?_setIfInBounds,hi]
      rw [r,e.same k (by omega),here]
      exact concat_split w z

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
