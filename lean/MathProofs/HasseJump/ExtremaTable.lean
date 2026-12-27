import MathProofs.HasseJump.ExtremaLink
import MathProofs.HasseJump.ExtremaPaint

/-! # Signed tables and the unary transitions -/
namespace HasseJump.Extrema
open Finset Sheets SignedBags
open scoped Classical
noncomputable section

abbrev Test (K : Type) := View K → ℕ → ℤ
abbrev Measure (K : Type) := Test K → ℤ

variable {V K : Type} [DecidableEq K]

def connect (X : Finset (Pin K)) (i j : K) (k : Test K) : Test K := fun s n =>
  if (i,true) ∈ X ∧ (j,false) ∈ X then
    if s.1 (i,true) < s.1 (j,false) then k s n
    else if s.1 (i,true) = s.1 (j,false) ∧ s.2 (i,true) ∧ s.2 (j,false) then
      -k (close i j s) (n+1)
    else 0
  else k s n

variable [Nonempty V] [Fintype V]

def entry (A : Finset V) (c : V → K) (E : Arcs V) (f : V → ℕ) : Measure K :=
  fun k => if Good E f then
    polarity (cardRel (tied E f)) * k (view A c (tied E f) f) (cardRel (tied E f)) else 0

variable [DecidableEq V] {A : Finset V} {c : V → K} {E : Arcs V} {i j : K}

def total (A : Finset V) (c : V → K) (E : Arcs V) : Measure K :=
  fun k => integral A fun f => entry A c E f k

theorem active_link (u : (i,true) ∈ pins A c) (v : (j,false) ∈ pins A c)
    (fresh : ∀ a ∈ group A c i, ∀ b ∈ group A c j, E a b = false)
    (f : V → ℕ) (k : Test K) :
    entry A c (fill E (group A c i) (group A c j)) f k =
      entry A c E f (connect (pins A c) i j k) := by
  let x := witness A c f (i,true)
  let y := witness A c f (j,false)
  have bx : Best (group A c i) true f x := witness_best u f
  have by' : Best (group A c j) false f y := witness_best v f
  let D := fill E (group A c i) (group A c j)
  let s := view A c (tied E f) f
  have cmp := view_order A c (tied E f) f
  have lt : s.1 (i,true) < s.1 (j,false) ↔ f x < f y := (cmp.lt u v).symm
  have eq : s.1 (i,true) = s.1 (j,false) ↔ f x = f y := (cmp.eq u v).symm
  have go (n : ℕ) : connect (pins A c) i j k s n =
      if f x < f y then k s n
        else if f x = f y ∧ Clear E (group A c i) (group A c j) f then
          -k (close i j s) (n+1) else 0 := by
    have free : s.2 (i,true) ∧ s.2 (j,false) ↔ Clear E (group A c i) (group A c j) f :=
      and_congr (view_slot u) (view_slot v)
    simp only [connect,ite_eq_left (And.intro u v),lt,eq,free]
  by_cases h : Good E f
  · rw [entry,entry,ite_eq_left h,go]
    by_cases l : f x < f y
    · have strict : ∀ a ∈ group A c i, ∀ b ∈ group A c j, f a < f b :=
        fun a ha b hb => lt_of_le_of_lt (bx.2 a ha) (lt_of_lt_of_le l (by'.2 b hb))
      obtain ⟨ok,t⟩ := strict_fill (E := E) strict
      rw [ite_eq_left (ok.mpr h),t,ite_eq_left l]
    · rw [ite_eq_right l]
      by_cases z : f x = f y ∧ Clear E (group A c i) (group A c j) f
      · obtain ⟨ok,t⟩ := clear_fill bx by' z.1 z.2 h
        have ne : tied E f x y = false := (z.2.1 x bx).1 y
        rw [ite_eq_left ok,t,added_card ne,close_view bx by',ite_eq_left z,polarity_add]
        have m : polarity 1 = -1 := by norm_num [polarity]
        rw [m]
        ring
      · have bad : ¬ Good D f := by
          intro g
          have t := le_antisymm (g.1 x y (filled.mpr (.inr ⟨bx.1,by'.1⟩))) (le_of_not_gt l)
          exact z ⟨t,clear_of_fill bx by' t fresh g⟩
        rw [ite_eq_right bad,ite_eq_right z,mul_zero]
  · have bad : ¬ Good D f := fun g => h (old g)
    rw [entry,entry,ite_eq_right bad,ite_eq_right h]

theorem connect_total (fresh : ∀ a ∈ group A c i, ∀ b ∈ group A c j, E a b = false) :
    total A c (fill E (group A c i) (group A c j)) =
      fun k => total A c E (connect (pins A c) i j k) := by
  by_cases h : (i,true) ∈ pins A c ∧ (j,false) ∈ pins A c
  · funext k
    exact congrArg (integral A) (funext fun f => active_link h.1 h.2 fresh f k)
  · have eq : fill E (group A c i) (group A c j) = E := by
      funext x y
      apply Bool.eq_iff_iff.mpr
      exact filled.trans (or_iff_left fun t =>
        h ⟨present.mpr ⟨x,t.1⟩,present.mpr ⟨y,t.2⟩⟩)
    rw [eq]
    funext k
    have idle : connect (pins A c) i j k = k := by
      funext s n
      exact ite_eq_right h
    exact congrArg (total A c E) idle.symm

theorem paint_total [Nonempty K] (A : Finset V) (c : V → K) (q : K → K) (E : Arcs V) :
    total A (q ∘ c) E = fun k => total A c E fun s =>
      k (paint (pins A c) (pins A (q ∘ c)) q s) := by
  funext k
  simp only [total,entry,paint_view]

end
end HasseJump.Extrema
