import MathProofs.DyadicRank.BitmapPaint

/-! View the same table of live allocations through either pair
of endpoints. The bitmap is an exact index, including after a free.
No two table slots can own the same bit. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Arena (Word)
variable {α : Type} {D : ℕ} {i : ℕ} {t : α}
variable {f g : ℕ → Option α} {a u : Array Bool} {lo hi : α → Word D}

structure Edit (f g : ℕ → Option α) (i : ℕ) (x y : Option α) : Prop where
  old : f i = x
  new : g i = y
  other : ∀ l, l ≠ i → g l = f l

def Owns (f : ℕ → Option α) (lo hi : α → Word D) (i j : ℕ) : Prop :=
  ∃ t, f i = some t ∧ (lo t).val ≤ j ∧ j < (hi t).val

structure Ledger (a : Array Bool) (f : ℕ → Option α) (lo hi : α → Word D) : Prop where
  bound : ∀ i t, f i = some t → (hi t).val ≤ a.size
  busy : ∀ j, a[j]? = some true ↔ ∃ i, Owns f lo hi i j
  unique : ∀ i l j, Owns f lo hi i j → Owns f lo hi l j → i = l

theorem blank (m : ℕ) (h : ∀ j, f j = none) (lo hi : α → Word D) :
    Ledger (Array.replicate m false) f lo hi := by
  refine ⟨by simp [h],?_,by simp [Owns,h]⟩
  intro j
  by_cases hj : j < m <;> simp [Owns,h,Array.getElem?_replicate,hj]

private theorem at_slot {j : ℕ} (h : f i = some t) :
    Owns f lo hi i j ↔ (lo t).val ≤ j ∧ j < (hi t).val := by
  simp [Owns,h]

private theorem elsewhere {j l : ℕ} (h : g l = f l) :
    Owns g lo hi l j ↔ Owns f lo hi l j := by
  rw [Owns,Owns,h]

theorem Ledger.insert (h : Ledger a f lo hi) (e : Edit f g i none (some t))
    (hb : (hi t).val ≤ a.size)
    (free : ∀ j, (lo t).val ≤ j → j < (hi t).val → a[j]? = some false)
    (w : Changed a u (lo t).val (hi t).val true) : Ledger u g lo hi := by
  have prior : ∀ l j, l ≠ i → Owns g lo hi l j →
      Owns f lo hi l j ∧ ¬ ((lo t).val ≤ j ∧ j < (hi t).val) := by
    intro l j hl hp
    have ho := (elsewhere (lo := lo) (hi := hi) (j := j) (e.other l hl)).mp hp
    refine ⟨ho,fun hx => ?_⟩
    have ha := (h.busy j).mpr ⟨l,ho⟩
    rw [free j hx.1 hx.2] at ha
    cases ha
  refine ⟨?_,?_,?_⟩
  · intro l s hl
    rw [w.size]
    by_cases eq : l = i
    · subst l
      rw [e.new] at hl
      exact Option.some.inj hl ▸ hb
    rw [e.other l eq] at hl
    exact h.bound l s hl
  · intro j
    constructor
    · intro hu
      by_cases hx : (lo t).val ≤ j ∧ j < (hi t).val
      · exact ⟨i,t,e.new,hx⟩
      rw [w.outside j hx] at hu
      obtain ⟨l,hl⟩ := (h.busy j).mp hu
      have hn : l ≠ i := by
        intro he
        subst l
        simp [Owns,e.old] at hl
      exact ⟨l,(elsewhere (e.other l hn)).mpr hl⟩
    · rintro ⟨l,hl⟩
      by_cases eq : l = i
      · subst l
        obtain ⟨hx,hy⟩ := (at_slot e.new).mp hl
        exact w.inside j hx hy
      obtain ⟨ho,hx⟩ := prior l j eq hl
      exact (w.outside j hx).trans ((h.busy j).mpr ⟨l,ho⟩)
  · intro l m j hl hm
    by_cases el : l = i
    · subst l
      by_contra hn
      exact (prior m j (Ne.symm hn) hm).2 ((at_slot e.new).mp hl)
    by_cases em : m = i
    · subst m
      exact ((prior l j el hl).2 ((at_slot e.new).mp hm)).elim
    exact h.unique l m j (prior l j el hl).1 (prior m j em hm).1

theorem Ledger.erase (h : Ledger a f lo hi) (e : Edit f g i (some t) none)
    (w : Changed a u (lo t).val (hi t).val false) : Ledger u g lo hi := by
  have prior : ∀ l j, Owns g lo hi l j → l ≠ i ∧ Owns f lo hi l j := by
    intro l j hl
    have hn : l ≠ i := by
      intro eq
      subst l
      simp [Owns,e.new] at hl
    exact ⟨hn,(elsewhere (e.other l hn)).mp hl⟩
  refine ⟨?_,?_,?_⟩
  · intro l s hl
    have hn : l ≠ i := by
      intro eq
      subst l
      rw [e.new] at hl
      contradiction
    rw [e.other l hn] at hl
    rw [w.size]
    exact h.bound l s hl
  · intro j
    constructor
    · intro hu
      have hx : ¬ ((lo t).val ≤ j ∧ j < (hi t).val) := by
        rintro ⟨hl,hr⟩
        rw [w.inside j hl hr] at hu
        cases hu
      rw [w.outside j hx] at hu
      obtain ⟨l,hl⟩ := (h.busy j).mp hu
      have hn : l ≠ i := by
        intro eq
        subst l
        exact hx ((at_slot e.old).mp hl)
      exact ⟨l,(elsewhere (e.other l hn)).mpr hl⟩
    · rintro ⟨l,hl⟩
      obtain ⟨hn,ho⟩ := prior l j hl
      have hx : ¬ ((lo t).val ≤ j ∧ j < (hi t).val) :=
        fun he => hn (h.unique l i j ho ⟨t,e.old,he⟩)
      exact (w.outside j hx).trans ((h.busy j).mpr ⟨l,ho⟩)
  · intro l m j hl hm
    exact h.unique l m j (prior l j hl).2 (prior m j hm).2

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
